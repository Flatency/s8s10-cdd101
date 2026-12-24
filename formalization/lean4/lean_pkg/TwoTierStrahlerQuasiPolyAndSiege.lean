/-!
# Track 55B (`s8s10-cdd101`): Two-Tier `[F, F]`-Quotiented Strahler Depth (`DetPolyRAM` / `DetSubQuasiPolyRAM` / `DetQuasiPolyRAM`), DAG No-Shared-Amplification Strahler Bound, & Pure-Kernel Balanced/Shared Siege Certification

Standalone Lean `4.24.0` formalization (`0` external imports, `0` forbidden tokens, 100% ZERO `Classical.choice` across all core, Part 5, Part 6, and Part 7 headline theorems — `[propext, Quot.sound]` / `[propext]` ONLY).

- **Parts 1–6** (inherited self-contained zero-import foundation from Track 53B & Track 54B):
  Exact `DyadPos` / `PAHomeo` algebra, `SegSLP` / `HierSegSLP` / `SymDag` evaluators and poly-RAM cost bounds, unconditional `P_raw` subadditivity (`dd_raw_superadd = 0`), full 10-tag operational `LS10` net semantics & `WireHom` bisimulation, and Strahler subadditive depth `ddStrahler`.
- **Part 7A (Two-Tier `[F, F]`-Quotiented Strahler Framework & Complexity Trichotomy)**:
  `TwoTierFFMeasure`, `QuotDeriv.ddStrahlerTwoTier`, `theorem_ddStrahlerTwoTier_eq_core`, `theorem_two_tier_self_square_and_shift_zero_strahler` (Tier-1 self-squaring & affine shifts cost `+0` Strahler), `theorem_two_tier_ff_strahler_size_bound`, `theorem_quasipoly_arith_bound`, `theorem_subquasipoly_loglog_arith_bound`, `theorem_loglog_superpolynomial_separation` (machine-proving `st_FF = O(log log N)` gives `DetSubQuasiPolyRAM = 2^{O(log N * log log N)}`, strictly super-polynomial rather than `DetPolyRAM`), and Headline #1 `theorem_two_tier_ff_strahler_poly_and_quasipoly` (operational 10-tag `LS10` `DetPolyRAM` / `DetSubQuasiPolyRAM` / `DetQuasiPolyRAM`).
- **Part 7B (DAG No-Shared-Amplification Strahler Bound & Constructive Sharpness Separation)**:
  Pure structural-fuel `dagStrahler`, `dagAmpMem`, `dagHasSharedAmp`, `dagOverlap` (zero axioms!), `theorem_dag_ampCount_ge_pow2_sub_one` (`2^(st - d_ov) <= |ampReach| + 1`, zero slack!), Headline #2 `theorem_no_shared_ff_amp_implies_strahler_le_logN` (`st_FF <= log2(|D_quot| + 1) + d_ov`), `theorem_operational_ls10_no_shared_amp_detQuasiPolyRAM`, and `theorem_shared_dag_overlap_breaks_logN` (`sharedAmpDag k` achieves `|D| = 2k + 3`, `st = k + 1`, `d_ov = k`, breaking `log2(|D|+1) = 3 < 6` at `k = 5`).
- **Part 7C & 7D (Pure-Kernel Balanced `st = 2` Real-`LS10` Witness & Grand Track 55B Master Capstone)**:
  `theorem_track55b_closed_utlc_and_balanced_kernel_witness` (pure-kernel `by decide`: closed-UTLC `utBalNestK1`, `utSharedNestSqK1`, `utSharedNestCantK1`, real-`LS10` `BalNest_g1_k2` 4-leaf balanced `st = 2` witness `(26,26)->50, (26,28)->51 -> 82` with `ddStrahler = 2, ddSuperAdd = 0`, `.affineRepeat` `+1`-rule self-squaring collapse on `ffD8_w1`, and `sharedAmpDag 5` separation) & `track55b_two_tier_strahler_quasipoly_master`.
-/

/-!
# Track 54B (`s8s10-cdd101`): Hierarchical Nested-Repeat `HierSegSLP`, Strahler Subadditive Depth `ddStrahler`, & Pure-Kernel Two-Large-`[F, F]` Siege Certification

Standalone Lean `4.24.0` formalization (`0` external imports, `0` forbidden tokens, ZERO `Classical.choice` on all core, Part 5, and Part 6 theorems — `[propext, Quot.sound]` ONLY).

- **Parts 1–5** (inherited self-contained zero-import foundation from Track 53B):
  Exact `DyadPos` / `PAHomeo` algebra, `SegSLP` / `SymDag` evaluators and poly-RAM cost bounds, two-tier `ddMul` theorem, and full 10-tag operational `LS10` net semantics & `WireHom` bisimulation.
- **Part 6A (`HierSegSLP` & Splice-Preserving `.affineRepeat`)**:
  `theorem_hierSegSLP_compile_sound`, `theorem_hierSegSLP_splice_O1_overhead` (`+4` periodic / `+5` affine `O(1)` DAG-node splice preserving exact `PAHomeo` semantics and strictly beating flat `O(k * |R|)` expansion for all `r >= 6, k >= 4`).
- **Part 6B (Unconditional `P_raw` Subadditivity & `dd_raw_superadd = 0`)**:
  `theorem_pa_comp_segs_length_le`, `theorem_pa_pieces_subadditive`, `theorem_splice_bounded_iff_ddSuperAdd_zero`, `theorem_raw_mul_delta_requires_two_large`, `theorem_ls10_raw_piece_subadditive_and_dd_raw_superadd_zero`.
- **Part 6C (Strahler Subadditive Depth `ddStrahler`, Infinite-Family Separation, & Operational `DetPolyRAM` Capstone)**:
  `theorem_ddStrahler_le_ddMul`, `theorem_strahler_subadditive_poly_bound`, `theorem_ddStrahler_linear_chain_separation` (`ddMul = m` vs `ddStrahler = 1`), `theorem_operational_ls10_hierSegSLP_strahler_detPolyRAM`.
- **Part 6D & 6E (Pure-Kernel Closed-UTLC Two-Large-`[F, F]` Witness Certification & Grand Track 54B Master Capstone)**:
  `theorem_two_large_ff_closed_utlc_kernel_witness` (pure-kernel `by decide`: `52`-step `utUA I` `[F, F]` generator + BOTH-`[F, F]` collision witnesses `ffD8` `(13, 12) -> 22` and `ffD18` `(29, 36) -> 56`), `track54b_hier_segslp_and_double_large_ff_master`.
-/

/-!
# Sprint 53 — Track 53B (Candidate 101 / s8s10-cdd101):
# Operational 10-Tag `LS10` / `S8S10` Interaction-Net Compiler into `SymDag` (`SegSLP` + `.affineRepeat`),
# Exact Active-Pair `ANN`/`COMM` & `Beta` Operational Bisimulation,
# Rule-by-Rule Two-Tier `ddMul` Accounting (All 25 Active Pairs), &
# Zero-`Classical.choice` End-to-End Operational `DetPolyRAM(n + u)` Capstone

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external modules (`Init`-only)
- ZERO forbidden tokens or custom foundations
- 100% computable operational 10-tag `LS10` interaction-net compiler (`Era`, `Beta`, `DupAnn`, `DupComm`,
  `DupApp`, `DupLam`, `DupLApp`, plus all 6 demand-control rules — all 25 active pairs!) directly into
  `SymDag` (`SegSLP` + `.affineRepeat` + `compSegSLP_sym_auto` + binary-lifting `evalSegSLP`)
- ZERO `Classical.choice` (`[propext, Quot.sound]` only!) on:
  * `theorem_ls10_wireHom_bisimulation`
  * `theorem_ls10_rules_ddMul_accounting`
  * `theorem_ls10_trace_height_and_atoms_bound`
  * `theorem_two_tier_global_dd_mul_bound`
  * `theorem_operational_ls10_ddMul_implies_detPolyRAM`
  * `theorem_ls10_symDag_kernel_witnesses`
  * `theorem_evalSegSLP_sound`, `theorem_evalSegSLP_polyram_cost`, `theorem_segSlp_inv_sound`
-/

namespace S8S10.TwoTierStrahlerQuasiPolyAndSiege

/-! ============================================================================
    PART 0: Constructive Utilities, Exact `DyadPos` / `DyadInt`, `PAHomeo`, & `SegSLP`
    ============================================================================ -/

def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one : log2Nat 1 = 0 := by simp [log2Nat]

theorem log2Nat_step {n : Nat} (h : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k => simp [log2Nat]; congr 1; omega

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a < 2
    · have : log2Nat a = 0 := by
        cases a with
        | zero => exact log2Nat_zero
        | succ m => cases m with | zero => exact log2Nat_one | succ _ => omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_step ha2, log2Nat_step hb2]
      have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right h
      have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have := ih (a / 2) hlt hdiv
      omega

theorem pow2_log2Nat_le {q : Nat} (hq : 1 ≤ q) : 2 ^ log2Nat q ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq2 : q < 2
    · have : q = 1 := by omega
      subst this; simp [log2Nat_one]
    · have h2 : 2 ≤ q := by omega
      rw [log2Nat_step h2]
      have hlt : q / 2 < q := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (q / 2) hlt (by omega)
      have hp : 2 ^ (1 + log2Nat (q / 2)) = 2 * 2 ^ log2Nat (q / 2) := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      rw [hp]; omega

theorem pow2_log2Nat_succ_gt (n : Nat) : n < 2 ^ (log2Nat n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · cases n with
      | zero => simp [log2Nat_zero]
      | succ m => cases m with | zero => simp [log2Nat_one] | succ _ => omega
    · have hge : 2 ≤ n := by omega
      rw [log2Nat_step hge]
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / 2) hlt
      have hp : 2 ^ (1 + log2Nat (n / 2) + 1) = 2 * 2 ^ (log2Nat (n / 2) + 1) := by
        rw [show 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 by omega, Nat.pow_succ]; omega
      rw [hp]; omega

/-- Exact ceiling log2 for binary-split recursion depth on `.geomRun` / `.repeat` / `.affineRepeat`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else log2Nat (n - 1) + 1

theorem ceilLog2_le_log2Nat_succ (n : Nat) : ceilLog2 n ≤ log2Nat (n + 1) + 1 := by
  unfold ceilLog2
  by_cases h : n ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    have := log2Nat_mono (show n - 1 ≤ n + 1 by omega)
    omega

theorem ceilLog2_div2_succ_le {n : Nat} (hn : 2 ≤ n) : ceilLog2 (n / 2) + 1 ≤ ceilLog2 n := by
  unfold ceilLog2
  have hn1 : ¬ (n ≤ 1) := by omega
  simp only [hn1, ↓reduceIte]
  by_cases hd : n / 2 ≤ 1
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, ↓reduceIte]
    have hge : 2 ≤ n - 1 := by omega
    rw [log2Nat_step hge]
    have hm := log2Nat_mono (show n / 2 - 1 ≤ (n - 1) / 2 by omega)
    omega

theorem ceilLog2_sub_div2_succ_le {n : Nat} (hn : 2 ≤ n) : ceilLog2 (n - n / 2) + 1 ≤ ceilLog2 n := by
  unfold ceilLog2
  have hn1 : ¬ (n ≤ 1) := by omega
  simp only [hn1, ↓reduceIte]
  by_cases hd : n - n / 2 ≤ 1
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, ↓reduceIte]
    have hge : 2 ≤ n - 1 := by omega
    rw [log2Nat_step hge]
    have hm := log2Nat_mono (show (n - n / 2) - 1 ≤ (n - 1) / 2 by omega)
    omega

theorem log2Nat_pow2 (j : Nat) : log2Nat (2 ^ j) = j := by
  induction j with
  | zero => exact log2Nat_one
  | succ j ih =>
    have hge : 2 ≤ 2 ^ (j + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_pow j 2 (by omega); omega
    rw [log2Nat_step hge,
        show 2 ^ (j + 1) / 2 = 2 ^ j by rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by omega), ih]
    omega

theorem log2Nat_pow2_succ_le (k : Nat) : log2Nat (2 ^ k + 1) ≤ k + 1 := by
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  have hm := log2Nat_mono hle
  rwa [log2Nat_pow2 (k + 1)] at hm

/-- Clean constructive exponential dominance: `n` beats `C * log2Nat (n + 1) + K`! -/
theorem linear_beats_log2 (C K : Nat) : ∃ n : Nat, C * log2Nat (n + 1) + K < n := by
  have hsq : ∀ t : Nat, (t + 1) * (t + 1) < 2 ^ (t + 4) := by
    intro t; induction t with
    | zero => decide
    | succ m ih =>
      cases m with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ j =>
          have hih : (j + 3) * (j + 3) < 2 ^ (j + 6) := ih
          have hp : 2 ^ (j + 7) = 2 ^ (j + 6) * 2 := by rw [Nat.pow_succ]
          have h1 : (j + 4) * (j + 4) = j * j + 8 * j + 16 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          have h2 : (j + 3) * (j + 3) = j * j + 6 * j + 9 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          change (j + 4) * (j + 4) < 2 ^ (j + 7)
          omega
  let t := C + K + 5
  refine ⟨2 ^ (t + 4), ?_⟩
  have hl := log2Nat_pow2_succ_le (t + 4)
  have h1 : C * log2Nat (2 ^ (t + 4) + 1) ≤ C * (t + 5) := Nat.mul_le_mul_left C hl
  have h2 : C * (t + 5) + K ≤ (t + 1) * (t + 1) := by
    have hC : C ≤ t - 5 := by omega
    have hK : K ≤ t - 5 := by omega
    have hm1 : C * (t + 5) ≤ (t - 5) * (t + 5) := Nat.mul_le_mul_right (t + 5) hC
    have hm2 : (t - 5) * (t + 5) + (t - 5) ≤ (t + 1) * (t + 1) := by
      have ha : (t - 5) * (t + 5) + (t - 5) = (t - 5) * (t + 6) := by
        rw [Nat.mul_add (t - 5) (t + 5) 1, Nat.mul_one]
      rw [ha]
      have hb : (t - 5) * (t + 6) = (t - 5) * (t - 5) + 11 * (t - 5) := by
        rw [show t + 6 = (t - 5) + 11 by omega, Nat.mul_add, Nat.mul_comm (t - 5) 11]
      have hc : (t + 1) * (t + 1) = (t - 5) * (t - 5) + 12 * (t - 5) + 36 := by
        rw [show t + 1 = (t - 5) + 6 by omega, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      omega
    omega
  have h3 := hsq t
  omega

-- =============================================================================
-- Exact Dyadic Arithmetic (`DyadPos` & `DyadInt`) — 100% Constructive!
-- =============================================================================

structure DyadPos where
  oddHalf : Nat
  exp     : Int
  deriving DecidableEq, Repr

def DyadPos.one  : DyadPos := ⟨0, 0⟩
def DyadPos.two  : DyadPos := ⟨0, 1⟩
def DyadPos.half : DyadPos := ⟨0, -1⟩
def DyadPos.mant (d : DyadPos) : Nat := 2 * d.oddHalf + 1
def DyadPos.scale (d : DyadPos) (s : Int) : DyadPos := ⟨d.oddHalf, d.exp + s⟩

def stripTwosAux : Nat → Nat → Int → DyadPos
  | 0, _, e => ⟨0, e⟩
  | fuel + 1, m, e =>
    if m = 0 then ⟨0, e⟩
    else if m % 2 = 0 then stripTwosAux fuel (m / 2) (e + 1)
    else ⟨m / 2, e⟩

def stripTwos (m : Nat) (e : Int) : DyadPos := stripTwosAux m m e

def DyadPos.cmp (a b : DyadPos) : Ordering :=
  if a.exp ≥ b.exp then
    compare (a.mant * 2 ^ (a.exp - b.exp).toNat) b.mant
  else
    compare a.mant (b.mant * 2 ^ (b.exp - a.exp).toNat)

def DyadPos.add (a b : DyadPos) : DyadPos :=
  if a.exp ≥ b.exp then
    stripTwos (a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant) b.exp
  else
    stripTwos (a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp

def DyadPos.sub (a b : DyadPos) : DyadPos :=
  if a.exp ≥ b.exp then
    stripTwos (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp
  else
    stripTwos (a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp

structure DyadInt where
  num : Int
  exp : Int
  deriving DecidableEq, Repr

def DyadInt.zero : DyadInt := ⟨0, 0⟩
def DyadInt.ofDyadPos (d : DyadPos) : DyadInt := ⟨(d.mant : Int), d.exp⟩
def DyadInt.neg (a : DyadInt) : DyadInt := ⟨-a.num, a.exp⟩
def DyadInt.ofInt (z : Int) : DyadInt := ⟨z, 0⟩
def DyadInt.scale (a : DyadInt) (s : Int) : DyadInt := ⟨a.num, a.exp + s⟩

def DyadInt.add (a b : DyadInt) : DyadInt :=
  if a.exp ≥ b.exp then
    ⟨a.num * (2 ^ (a.exp - b.exp).toNat : Nat) + b.num, b.exp⟩
  else
    ⟨a.num + b.num * (2 ^ (b.exp - a.exp).toNat : Nat), a.exp⟩

def DyadInt.toFloorInt (a : DyadInt) : Int :=
  if 0 ≤ a.exp then a.num * (2 ^ a.exp.toNat : Nat)
  else a.num / (2 ^ (-a.exp).toNat : Nat)

def DyadInt.eqv (a b : DyadInt) : Prop :=
  if a.exp ≥ b.exp then
    a.num * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) = b.num
  else
    a.num = b.num * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int)

def DyadInt.lt (a b : DyadInt) : Prop :=
  let e := min a.exp b.exp
  a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) <
  b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int)

theorem int_pow2_pos (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) := by
  have h : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2); omega

theorem int_pow2_add (m n : Nat) :
    ((2 ^ (m + n) : Nat) : Int) = ((2 ^ m : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
  rw [Nat.pow_add, Int.natCast_mul]

theorem int_mul_pow2_cancel_right {x y : Int} {k : Nat}
    (h : x * ((2 ^ k : Nat) : Int) = y * ((2 ^ k : Nat) : Int)) : x = y := by
  have hpos := int_pow2_pos k
  exact Int.eq_of_mul_eq_mul_right (by omega) h

theorem DyadInt.eqv_iff_common (a b : DyadInt) :
    a.eqv b ↔
    ∀ e : Int, e ≤ a.exp → e ≤ b.exp →
      a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) =
      b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  constructor
  · intro hab e hea heb
    unfold DyadInt.eqv at hab
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte] at hab
      have hsplit : (a.exp - e).toNat = (a.exp - b.exp).toNat + (b.exp - e).toNat := by omega
      rw [hsplit, int_pow2_add, ← Int.mul_assoc, hab]
    · simp only [hge, ↓reduceIte] at hab
      have hsplit : (b.exp - e).toNat = (b.exp - a.exp).toNat + (a.exp - e).toNat := by omega
      rw [hsplit, int_pow2_add, ← Int.mul_assoc, ← hab]
  · intro hall
    unfold DyadInt.eqv
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte]
      have h := hall b.exp (by omega) (by omega)
      have h0 : (b.exp - b.exp).toNat = 0 := by omega
      rw [h0] at h; simpa using h
    · simp only [hge, ↓reduceIte]
      have h := hall a.exp (by omega) (by omega)
      have h0 : (a.exp - a.exp).toNat = 0 := by omega
      rw [h0] at h; simpa using h

theorem DyadInt.eqv_refl (a : DyadInt) : a.eqv a := by
  rw [DyadInt.eqv_iff_common]; intro _ _ _; rfl

theorem DyadInt.eqv_symm {a b : DyadInt} (h : a.eqv b) : b.eqv a := by
  rw [DyadInt.eqv_iff_common] at h ⊢; intro e heb hea; exact (h e hea heb).symm

theorem DyadInt.eqv_trans {a b c : DyadInt} (hab : a.eqv b) (hbc : b.eqv c) : a.eqv c := by
  rw [DyadInt.eqv_iff_common] at hab hbc ⊢
  intro e hea hec
  let m := min e b.exp
  have h1 := hab m (by omega) (by omega)
  have h2 := hbc m (by omega) (by omega)
  have heq : a.num * ((2 ^ (a.exp - m).toNat : Nat) : Int) =
             c.num * ((2 ^ (c.exp - m).toNat : Nat) : Int) := h1.trans h2
  have ha : (a.exp - m).toNat = (a.exp - e).toNat + (e - m).toNat := by omega
  have hc : (c.exp - m).toNat = (c.exp - e).toNat + (e - m).toNat := by omega
  rw [ha, hc, int_pow2_add, int_pow2_add, ← Int.mul_assoc, ← Int.mul_assoc] at heq
  exact int_mul_pow2_cancel_right heq

theorem DyadInt.add_exp (a b : DyadInt) : (a.add b).exp = min a.exp b.exp := by
  unfold DyadInt.add; by_cases h : a.exp ≥ b.exp <;> simp only [h, ↓reduceIte] <;> omega

theorem DyadInt.add_val_at (a b : DyadInt) (e : Int) (he : e ≤ min a.exp b.exp) :
    (a.add b).exp = min a.exp b.exp ∧
    (a.add b).num * ((2 ^ ((a.add b).exp - e).toNat : Nat) : Int) =
    a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) +
    b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  unfold DyadInt.add
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = b.exp := by omega
    refine ⟨hmin.symm, ?_⟩
    have hsplit : (a.exp - e).toNat = (a.exp - b.exp).toNat + (b.exp - e).toNat := by omega
    rw [Int.add_mul, Int.mul_assoc, ← int_pow2_add, ← hsplit]
  · simp only [hge, ↓reduceIte]
    have hmin : min a.exp b.exp = a.exp := by omega
    refine ⟨hmin.symm, ?_⟩
    have hsplit : (b.exp - e).toNat = (b.exp - a.exp).toNat + (a.exp - e).toNat := by omega
    rw [Int.add_mul, Int.mul_assoc, ← int_pow2_add, ← hsplit]

theorem DyadInt.add_congr {a1 a2 b1 b2 : DyadInt} (ha : a1.eqv a2) (hb : b1.eqv b2) :
    (a1.add b1).eqv (a2.add b2) := by
  rw [DyadInt.eqv_iff_common] at ha hb ⊢
  intro e he1 he2; rw [DyadInt.add_exp] at he1 he2
  rw [(DyadInt.add_val_at a1 b1 e he1).2, (DyadInt.add_val_at a2 b2 e he2).2]
  have ha' := ha e (by omega) (by omega); have hb' := hb e (by omega) (by omega); omega

theorem DyadInt.add_comm_eqv (a b : DyadInt) : (a.add b).eqv (b.add a) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2; rw [DyadInt.add_exp] at he1 he2
  rw [(DyadInt.add_val_at a b e he1).2, (DyadInt.add_val_at b a e he2).2]; omega

theorem DyadInt.add_assoc_eqv (a b c : DyadInt) : ((a.add b).add c).eqv (a.add (b.add c)) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2; rw [DyadInt.add_exp, DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at (a.add b) c e (by rw [DyadInt.add_exp]; omega)
  have h1a := DyadInt.add_val_at a b e (by omega)
  have h2 := DyadInt.add_val_at a (b.add c) e (by rw [DyadInt.add_exp]; omega)
  have h2b := DyadInt.add_val_at b c e (by omega)
  rw [h1.2, h1a.2, h2.2, h2b.2]; omega

theorem DyadInt.add_zero_left_eqv (a : DyadInt) : (DyadInt.zero.add a).eqv a := by
  rw [DyadInt.eqv_iff_common]; intro e he1 _; rw [DyadInt.add_exp] at he1
  rw [(DyadInt.add_val_at DyadInt.zero a e he1).2]; simp [DyadInt.zero]

theorem DyadInt.add_zero_right_eqv (a : DyadInt) : (a.add DyadInt.zero).eqv a :=
  DyadInt.eqv_trans (DyadInt.add_comm_eqv a DyadInt.zero) (DyadInt.add_zero_left_eqv a)

theorem DyadInt.add_neg_eqv (a : DyadInt) : (a.add a.neg).eqv DyadInt.zero := by
  rw [DyadInt.eqv_iff_common]; intro e he1 _; rw [DyadInt.add_exp] at he1
  rw [(DyadInt.add_val_at a a.neg e he1).2]
  simp only [DyadInt.neg, DyadInt.zero, Int.zero_mul, Int.neg_mul]; omega

theorem DyadInt.neg_congr {a b : DyadInt} (h : a.eqv b) : a.neg.eqv b.neg := by
  rw [DyadInt.eqv_iff_common] at h ⊢; intro e ha hb
  simp only [DyadInt.neg, Int.neg_mul]; have := h e ha hb; omega

theorem DyadInt.neg_add_eqv (a b : DyadInt) : (a.add b).neg.eqv (a.neg.add b.neg) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  change e ≤ (a.add b).exp at he1; rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b e he1
  have h2 := DyadInt.add_val_at a.neg b.neg e he2
  simp only [DyadInt.neg, Int.neg_mul] at h2 ⊢; rw [h1.2, h2.2]; omega

theorem DyadInt.scale_congr {a b : DyadInt} (s : Int) (h : a.eqv b) : (a.scale s).eqv (b.scale s) := by
  rw [DyadInt.eqv_iff_common] at h ⊢; intro e ha hb; simp only [DyadInt.scale] at ha hb ⊢
  have h' := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h'

theorem DyadInt.scale_add_eqv (a b : DyadInt) (s : Int) :
    ((a.add b).scale s).eqv ((a.scale s).add (b.scale s)) := by
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  change e ≤ (a.add b).exp + s at he1; rw [DyadInt.add_exp] at he1 he2
  have h1 := DyadInt.add_val_at a b (e - s) (by omega)
  have h2 := DyadInt.add_val_at (a.scale s) (b.scale s) e (by simp only [DyadInt.scale] at he2 ⊢; omega)
  simp only [DyadInt.scale] at h2 ⊢
  have h0 : (a.add b).exp + s - e = (a.add b).exp - (e - s) := by omega
  have ha : a.exp + s - e = a.exp - (e - s) := by omega
  have hb : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h0, h1.2, h2.2, ha, hb]

theorem DyadInt.ofInt_add_eqv (x y : Int) :
    (DyadInt.ofInt x |>.add (DyadInt.ofInt y)).eqv (DyadInt.ofInt (x + y)) := by
  unfold DyadInt.add DyadInt.ofInt DyadInt.eqv; simp

theorem DyadInt.ofInt_neg_eqv (x : Int) :
    (DyadInt.ofInt x).neg.eqv (DyadInt.ofInt (-x)) := by
  unfold DyadInt.neg DyadInt.ofInt DyadInt.eqv; simp

theorem DyadInt.eqv_ofInt_toFloorInt {a : DyadInt} {z : Int} (h : a.eqv (DyadInt.ofInt z)) :
    a.toFloorInt = z := by
  unfold DyadInt.eqv DyadInt.ofInt at h; unfold DyadInt.toFloorInt
  by_cases h0 : 0 ≤ a.exp
  · have hge : a.exp ≥ 0 := by omega
    simp only [hge, ↓reduceIte, Int.sub_zero] at h; simp only [h0, ↓reduceIte]; exact h
  · have hge : ¬ (a.exp ≥ 0) := by omega
    simp only [hge, ↓reduceIte, Int.zero_sub] at h; simp only [h0, ↓reduceIte]; rw [h]
    have hpos : ((2 ^ (-a.exp).toNat : Nat) : Int) ≠ 0 := by have := int_pow2_pos (-a.exp).toNat; omega
    exact Int.mul_ediv_cancel z hpos

theorem stripTwosAux_eqv (fuel m : Nat) (e : Int) (hm : 0 < m) (hfl : m ≤ fuel) :
    (DyadInt.ofDyadPos (stripTwosAux fuel m e)).eqv ⟨(m : Int), e⟩ := by
  induction fuel generalizing m e with
  | zero => exact False.elim (by omega)
  | succ fuel ih =>
    unfold stripTwosAux
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hrec := ih (m / 2) (e + 1) (by omega) (by omega)
      refine DyadInt.eqv_trans hrec ?_; unfold DyadInt.eqv
      have hge : e + 1 ≥ e := by omega
      simp only [hge, ↓reduceIte]
      have h1 : (e + 1 - e).toNat = 1 := by omega
      rw [h1]; omega
    · simp only [hev, ↓reduceIte]
      unfold DyadInt.ofDyadPos DyadPos.mant DyadInt.eqv
      have hge : e ≥ e := by omega
      simp only [hge, ↓reduceIte]
      have h0 : (e - e).toNat = 0 := by omega
      rw [h0]; simp; omega

theorem stripTwos_eqv (m : Nat) (e : Int) (hm : 0 < m) :
    (DyadInt.ofDyadPos (stripTwos m e)).eqv ⟨(m : Int), e⟩ :=
  stripTwosAux_eqv m m e hm (Nat.le_refl m)

theorem DyadPos.eq_of_eqv {a b : DyadPos}
    (h : (DyadInt.ofDyadPos a).eqv (DyadInt.ofDyadPos b)) : a = b := by
  unfold DyadInt.eqv DyadInt.ofDyadPos at h
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h
    by_cases heq : a.exp = b.exp
    · have h0 : (a.exp - b.exp).toNat = 0 := by omega
      rw [h0] at h; simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one] at h
      have hm : a.mant = b.mant := Int.ofNat.inj h
      unfold DyadPos.mant at hm; cases a; cases b; simp only at heq hm; congr <;> omega
    · exfalso
      have hk : 1 ≤ (a.exp - b.exp).toNat := by omega
      have h2 : 2 ^ (a.exp - b.exp).toNat = 2 ^ ((a.exp - b.exp).toNat - 1) * 2 := by
        have : (a.exp - b.exp).toNat = ((a.exp - b.exp).toNat - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      have hnat : a.mant * 2 ^ (a.exp - b.exp).toNat = b.mant := by
        have : ((a.mant * 2 ^ (a.exp - b.exp).toNat : Nat) : Int) = (b.mant : Int) := by
          rw [Int.natCast_mul]; exact h
        exact Int.ofNat.inj this
      rw [h2, ← Nat.mul_assoc] at hnat; unfold DyadPos.mant at hnat; omega
  · simp only [hge, ↓reduceIte] at h; exfalso
    have hk : 1 ≤ (b.exp - a.exp).toNat := by omega
    have h2 : 2 ^ (b.exp - a.exp).toNat = 2 ^ ((b.exp - a.exp).toNat - 1) * 2 := by
      have : (b.exp - a.exp).toNat = ((b.exp - a.exp).toNat - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hnat : a.mant = b.mant * 2 ^ (b.exp - a.exp).toNat := by
      have : (a.mant : Int) = ((b.mant * 2 ^ (b.exp - a.exp).toNat : Nat) : Int) := by
        rw [Int.natCast_mul]; exact h
      exact Int.ofNat.inj this
    rw [h2, ← Nat.mul_assoc] at hnat; unfold DyadPos.mant at hnat; omega

theorem DyadPos.add_eqv (a b : DyadPos) :
    (DyadInt.ofDyadPos (a.add b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b)) := by
  unfold DyadPos.add DyadInt.add DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant := by unfold DyadPos.mant; omega
    simpa [Int.natCast_add, Int.natCast_mul] using stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat + b.mant) b.exp hpos
  · simp only [hge, ↓reduceIte]
    have hpos : 0 < a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat := by unfold DyadPos.mant; omega
    simpa [Int.natCast_add, Int.natCast_mul] using stripTwos_eqv (a.mant + b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp hpos

theorem DyadPos.cmp_eq_eqv {a b : DyadPos} (h : a.cmp b = .eq) :
    (DyadInt.ofDyadPos a).eqv (DyadInt.ofDyadPos b) := by
  unfold DyadPos.cmp at h; unfold DyadInt.eqv DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢; rw [← Int.natCast_mul, (Nat.compare_eq_eq).mp h]
  · simp only [hge, ↓reduceIte] at h ⊢; rw [← Int.natCast_mul, (Nat.compare_eq_eq).mp h]

theorem DyadPos.cmp_gt_sub_eqv {a b : DyadPos} (h : a.cmp b = .gt) :
    (DyadInt.ofDyadPos (a.sub b)).eqv ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos b).neg) := by
  unfold DyadPos.cmp at h; unfold DyadPos.sub DyadInt.add DyadInt.neg DyadInt.ofDyadPos
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := (Nat.compare_eq_gt).mp h
    have hs := stripTwos_eqv (a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant) b.exp (by omega)
    refine DyadInt.eqv_trans hs ?_; unfold DyadInt.eqv
    have hr : b.exp ≥ b.exp := by omega
    simp only [hr, ↓reduceIte]; have h0 : (b.exp - b.exp).toNat = 0 := by omega
    rw [h0]
    have hsub_cast : ((a.mant * 2 ^ (a.exp - b.exp).toNat - b.mant : Nat) : Int) =
        (a.mant : Int) * ((2 ^ (a.exp - b.exp).toNat : Nat) : Int) - (b.mant : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    rw [hsub_cast]; simp; omega
  · simp only [hge, ↓reduceIte] at h ⊢
    have hlt := (Nat.compare_eq_gt).mp h
    have hs := stripTwos_eqv (a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat) a.exp (by omega)
    refine DyadInt.eqv_trans hs ?_; unfold DyadInt.eqv
    have hr : a.exp ≥ a.exp := by omega
    simp only [hr, ↓reduceIte]; have h0 : (a.exp - a.exp).toNat = 0 := by omega
    rw [h0]
    have hsub_cast : ((a.mant - b.mant * 2 ^ (b.exp - a.exp).toNat : Nat) : Int) =
        (a.mant : Int) - (b.mant : Int) * ((2 ^ (b.exp - a.exp).toNat : Nat) : Int) := by
      rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    rw [hsub_cast, Int.neg_mul]; simp; omega

theorem DyadPos.cmp_lt_sub_eqv {a b : DyadPos} (h : a.cmp b = .lt) :
    (DyadInt.ofDyadPos (b.sub a)).eqv ((DyadInt.ofDyadPos b).add (DyadInt.ofDyadPos a).neg) := by
  have hgt : b.cmp a = .gt := by
    unfold DyadPos.cmp at h ⊢
    by_cases hge : a.exp ≥ b.exp
    · simp only [hge, ↓reduceIte] at h
      have hlt := (Nat.compare_eq_lt).mp h
      by_cases heq : a.exp = b.exp
      · have hge2 : b.exp ≥ a.exp := by omega
        simp only [hge2, ↓reduceIte]
        have h0a : (a.exp - b.exp).toNat = 0 := by omega
        have h0b : (b.exp - a.exp).toNat = 0 := by omega
        rw [h0a] at hlt; rw [h0b]; exact (Nat.compare_eq_gt).mpr (by simpa using hlt)
      · have hge2 : ¬ (b.exp ≥ a.exp) := by omega
        simp only [hge2, ↓reduceIte]; exact (Nat.compare_eq_gt).mpr hlt
    · simp only [hge, ↓reduceIte] at h
      have hlt := (Nat.compare_eq_lt).mp h
      have hge2 : b.exp ≥ a.exp := by omega
      simp only [hge2, ↓reduceIte]; exact (Nat.compare_eq_gt).mpr hlt
  exact DyadPos.cmp_gt_sub_eqv hgt

theorem DyadInt.lt_iff_common (a b : DyadInt) :
    a.lt b ↔ ∀ e : Int, e ≤ a.exp → e ≤ b.exp →
      a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) <
      b.num * ((2 ^ (b.exp - e).toNat : Nat) : Int) := by
  unfold DyadInt.lt; constructor
  · intro h e ha hb
    let k := (min a.exp b.exp - e).toNat
    have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
    have hka : (a.exp - e).toNat = (a.exp - min a.exp b.exp).toNat + k := by omega
    have hkb : (b.exp - e).toNat = (b.exp - min a.exp b.exp).toNat + k := by omega
    rw [hka, hkb, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right h hp
  · intro hall; exact hall (min a.exp b.exp) (Int.min_le_left _ _) (Int.min_le_right _ _)

theorem DyadInt.lt_trans {a b c : DyadInt} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  rw [DyadInt.lt_iff_common] at hab hbc ⊢
  intro e ha hc; let e0 := min e b.exp
  have h1 := hab e0 (by omega) (by omega)
  have h2 := hbc e0 (by omega) (by omega)
  have h12 : a.num * ((2 ^ (a.exp - e0).toNat : Nat) : Int) < c.num * ((2 ^ (c.exp - e0).toNat : Nat) : Int) := by omega
  let k := (e - e0).toNat
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
  have hka : (a.exp - e0).toNat = (a.exp - e).toNat + k := by omega
  have hkc : (c.exp - e0).toNat = (c.exp - e).toNat + k := by omega
  rw [hka, hkc, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc] at h12
  by_cases hlt : a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) < c.num * ((2 ^ (c.exp - e).toNat : Nat) : Int)
  · exact hlt
  · have hle : c.num * ((2 ^ (c.exp - e).toNat : Nat) : Int) ≤ a.num * ((2 ^ (a.exp - e).toNat : Nat) : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp); omega

theorem DyadInt.lt_congr {a1 a2 b1 b2 : DyadInt} (ha : a1.eqv a2) (hb : b1.eqv b2) (h : a1.lt b1) : a2.lt b2 := by
  rw [DyadInt.eqv_iff_common] at ha hb; rw [DyadInt.lt_iff_common] at h ⊢
  intro e ha2 hb2; let e0 := min e (min a1.exp b1.exp)
  have h1 := ha e0 (by omega) (by omega); have h2 := hb e0 (by omega) (by omega)
  have h3 := h e0 (by omega) (by omega)
  have h4 : a2.num * ((2 ^ (a2.exp - e0).toNat : Nat) : Int) < b2.num * ((2 ^ (b2.exp - e0).toNat : Nat) : Int) := by omega
  let k := (e - e0).toNat
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := int_pow2_pos k
  have hka : (a2.exp - e0).toNat = (a2.exp - e).toNat + k := by omega
  have hkb : (b2.exp - e0).toNat = (b2.exp - e).toNat + k := by omega
  rw [hka, hkb, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc] at h4
  by_cases hlt : a2.num * ((2 ^ (a2.exp - e).toNat : Nat) : Int) < b2.num * ((2 ^ (b2.exp - e).toNat : Nat) : Int)
  · exact hlt
  · have hle : b2.num * ((2 ^ (b2.exp - e).toNat : Nat) : Int) ≤ a2.num * ((2 ^ (a2.exp - e).toNat : Nat) : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp); omega

theorem DyadInt.add_lt_add_left (c : DyadInt) {a b : DyadInt} (h : a.lt b) : (c.add a).lt (c.add b) := by
  rw [DyadInt.lt_iff_common] at h ⊢; intro e hca hcb; rw [DyadInt.add_exp] at hca hcb
  rw [(DyadInt.add_val_at c a e hca).2, (DyadInt.add_val_at c b e hcb).2]
  have hab := h e (by omega) (by omega); omega

theorem DyadInt.scale_lt {a b : DyadInt} (s : Int) (h : a.lt b) : (a.scale s).lt (b.scale s) := by
  rw [DyadInt.lt_iff_common] at h ⊢; intro e ha hb; simp only [DyadInt.scale] at ha hb ⊢
  have h0 := h (e - s) (by omega) (by omega)
  have h1 : a.exp + s - e = a.exp - (e - s) := by omega
  have h2 : b.exp + s - e = b.exp - (e - s) := by omega
  rw [h1, h2]; exact h0

theorem DyadInt.zero_lt_ofDyadPos (d : DyadPos) : DyadInt.zero.lt (DyadInt.ofDyadPos d) := by
  rw [DyadInt.lt_iff_common]; intro e _ _
  simp only [DyadInt.zero, DyadInt.ofDyadPos, Int.zero_mul]
  have hm : (0 : Int) < (d.mant : Int) := by unfold DyadPos.mant; omega
  exact Int.mul_pos hm (int_pow2_pos _)

theorem DyadPos.cmp_lt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .lt ↔ (DyadInt.ofDyadPos a).lt (DyadInt.ofDyadPos b) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos; dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]; have hmin : min a.exp b.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_lt]
    constructor <;> intro h <;> omega
  · simp only [hge, ↓reduceIte]; have hmin : min a.exp b.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_lt]
    constructor <;> intro h <;> omega

theorem DyadPos.cmp_gt_iff_dyadInt_lt (a b : DyadPos) :
    a.cmp b = .gt ↔ (DyadInt.ofDyadPos b).lt (DyadInt.ofDyadPos a) := by
  unfold DyadPos.cmp DyadInt.lt DyadInt.ofDyadPos; dsimp only
  by_cases hge : a.exp ≥ b.exp
  · simp only [hge, ↓reduceIte]; have hmin : min b.exp a.exp = b.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_gt]
    constructor <;> intro h <;> omega
  · simp only [hge, ↓reduceIte]; have hmin : min b.exp a.exp = a.exp := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.ofNat_one, Int.mul_one, Nat.compare_eq_gt]
    constructor <;> intro h <;> omega

theorem DyadPos.scale_zero (d : DyadPos) : d.scale 0 = d := by cases d; simp [DyadPos.scale]
theorem DyadPos.scale_add_exp (d : DyadPos) (s1 s2 : Int) : (d.scale s1).scale s2 = d.scale (s1 + s2) := by
  cases d; simp [DyadPos.scale, Int.add_assoc]

theorem DyadPos.scale_inj {a : DyadPos} {s1 s2 : Int} (h : a.scale s1 = a.scale s2) : s1 = s2 := by
  cases a; unfold DyadPos.scale at h; injection h with _ he; omega

theorem DyadPos.add_comm (a b : DyadPos) : a.add b = b.add a :=
  DyadPos.eq_of_eqv (DyadInt.eqv_trans (DyadPos.add_eqv a b)
    (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.add_eqv b a))))

theorem DyadPos.add_assoc (a b c : DyadPos) : (a.add b).add c = a.add (b.add c) :=
  DyadPos.eq_of_eqv (DyadInt.eqv_trans (DyadPos.add_eqv _ _)
    (DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv _ _) (DyadInt.eqv_refl _))
      (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
        (DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))
          (DyadInt.eqv_symm (DyadPos.add_eqv _ _))))))

theorem DyadPos.scale_add (a b : DyadPos) (s : Int) : (a.add b).scale s = (a.scale s).add (b.scale s) := by
  apply DyadPos.eq_of_eqv
  change ((DyadInt.ofDyadPos (a.add b)).scale s).eqv _
  exact DyadInt.eqv_trans (DyadInt.scale_congr s (DyadPos.add_eqv a b))
    (DyadInt.eqv_trans (DyadInt.scale_add_eqv _ _ s) (DyadInt.eqv_symm (DyadPos.add_eqv _ _)))

theorem DyadPos.cmp_eq_iff (a b : DyadPos) : a.cmp b = .eq ↔ a = b := by
  constructor
  · intro h; exact DyadPos.eq_of_eqv (DyadPos.cmp_eq_eqv h)
  · intro h; subst h; unfold DyadPos.cmp
    rw [if_pos (Int.le_refl a.exp), Int.sub_self]
    exact (Nat.compare_eq_eq).mpr (Nat.mul_one a.mant)

theorem DyadPos.cmp_self_eq (a : DyadPos) : a.cmp a = .eq := (DyadPos.cmp_eq_iff a a).mpr rfl

theorem DyadPos.cmp_flip_lt_gt {a b : DyadPos} (h : a.cmp b = .lt) : b.cmp a = .gt :=
  (DyadPos.cmp_gt_iff_dyadInt_lt b a).mpr ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h)

theorem DyadPos.cmp_flip_gt_lt {a b : DyadPos} (h : a.cmp b = .gt) : b.cmp a = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt b a).mpr ((DyadPos.cmp_gt_iff_dyadInt_lt a b).mp h)

theorem DyadPos.cmp_scale (a b : DyadPos) (s : Int) : (a.scale s).cmp (b.scale s) = a.cmp b := by
  cases h : a.cmp b with
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp h; subst heq; exact (DyadPos.cmp_eq_iff _ _).mpr rfl
  | lt => exact (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr (DyadInt.scale_lt s ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h))
  | gt => exact (DyadPos.cmp_gt_iff_dyadInt_lt _ _).mpr (DyadInt.scale_lt s ((DyadPos.cmp_gt_iff_dyadInt_lt a b).mp h))

theorem DyadPos.sub_scale {a b : DyadPos} (h : a.cmp b = .gt) (s : Int) :
    (a.scale s).sub (b.scale s) = (a.sub b).scale s := by
  have hs : (a.scale s).cmp (b.scale s) = .gt := by rw [DyadPos.cmp_scale, h]
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.cmp_gt_sub_eqv hs) (DyadInt.eqv_symm ?_)
  change ((DyadInt.ofDyadPos (a.sub b)).scale s).eqv _
  exact DyadInt.eqv_trans (DyadInt.scale_congr s (DyadPos.cmp_gt_sub_eqv h)) (DyadInt.scale_add_eqv _ _ s)

theorem DyadPos.cmp_lt_add_right (a b : DyadPos) : a.cmp (a.add b) = .lt := by
  rw [DyadPos.cmp_lt_iff_dyadInt_lt]
  exact DyadInt.lt_congr (DyadInt.add_zero_right_eqv _) (DyadInt.eqv_symm (DyadPos.add_eqv a b))
    (DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) (DyadInt.zero_lt_ofDyadPos b))

theorem DyadPos.cmp_gt_add_left (a b : DyadPos) : (a.add b).cmp a = .gt :=
  DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_add_right a b)

theorem DyadPos.add_sub_left (a b : DyadPos) : (a.add b).sub a = b := by
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.cmp_gt_sub_eqv (DyadPos.cmp_gt_add_left a b)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv a b) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  exact DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.add_neg_eqv _)) (DyadInt.add_zero_right_eqv _)

theorem DyadPos.add_left_cancel {a b c : DyadPos} (h : a.add b = a.add c) : b = c := by
  have hsub := congrArg (fun d => d.sub a) h
  dsimp only at hsub; rwa [DyadPos.add_sub_left, DyadPos.add_sub_left] at hsub

theorem DyadPos.sub_add_cancel {a b : DyadPos} (h : a.cmp b = .gt) : (a.sub b).add b = a := by
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.add_eqv _ _) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.cmp_gt_sub_eqv h) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.add_neg_eqv _))) ?_
  exact DyadInt.add_zero_right_eqv _

theorem DyadPos.cmp_sub_iff {x a b : DyadPos} (h : x.cmp a = .gt) :
    (x.sub a).cmp b = x.cmp (a.add b) := by
  have hxa : (x.sub a).add a = x := DyadPos.sub_add_cancel h
  cases hc : (x.sub a).cmp b with
  | eq =>
    have heq := (DyadPos.cmp_eq_iff _ _).mp hc
    symm; apply (DyadPos.cmp_eq_iff _ _).mpr; rw [← hxa, heq, DyadPos.add_comm]
  | lt =>
    symm; rw [DyadPos.cmp_lt_iff_dyadInt_lt]
    have hadd := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) ((DyadPos.cmp_lt_iff_dyadInt_lt _ _).mp hc)
    have hl : ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos (x.sub a))).eqv (DyadInt.ofDyadPos x) :=
      DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (by rw [hxa]; exact DyadInt.eqv_refl _))
    exact DyadInt.lt_congr hl (DyadInt.eqv_symm (DyadPos.add_eqv a b)) hadd
  | gt =>
    symm; rw [DyadPos.cmp_gt_iff_dyadInt_lt]
    have hadd := DyadInt.add_lt_add_left (DyadInt.ofDyadPos a) ((DyadPos.cmp_gt_iff_dyadInt_lt _ _).mp hc)
    have hr : ((DyadInt.ofDyadPos a).add (DyadInt.ofDyadPos (x.sub a))).eqv (DyadInt.ofDyadPos x) :=
      DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadPos.add_eqv _ _)) (by rw [hxa]; exact DyadInt.eqv_refl _))
    exact DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.add_eqv a b)) hr hadd

theorem DyadPos.cmp_add_left (a b c : DyadPos) : (a.add b).cmp (a.add c) = b.cmp c := by
  have h1 := DyadPos.cmp_sub_iff (x := a.add b) (a := a) (b := c) (DyadPos.cmp_gt_add_left a b)
  rw [DyadPos.add_sub_left] at h1; exact h1.symm

theorem DyadPos.cmp_lt_trans {a b c : DyadPos} (h1 : a.cmp b = .lt) (h2 : b.cmp c = .lt) : a.cmp c = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt a c).mpr
    (DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt a b).mp h1) ((DyadPos.cmp_lt_iff_dyadInt_lt b c).mp h2))

theorem DyadPos.cmp_le_trans {a b c : DyadPos} (h1 : a.cmp b ≠ .gt) (h2 : b.cmp c ≠ .gt) : a.cmp c ≠ .gt := by
  cases hc1 : a.cmp b with
  | gt => exact absurd hc1 h1
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp hc1; subst heq; exact h2
  | lt =>
    cases hc2 : b.cmp c with
    | gt => exact absurd hc2 h2
    | eq => have heq := (DyadPos.cmp_eq_iff b c).mp hc2; subst heq; rw [hc1]; intro k; cases k
    | lt => rw [DyadPos.cmp_lt_trans hc1 hc2]; intro k; cases k

theorem DyadPos.cmp_le_lt_trans {a b c : DyadPos} (h1 : a.cmp b ≠ .gt) (h2 : b.cmp c = .lt) : a.cmp c = .lt := by
  cases hc1 : a.cmp b with
  | gt => exact absurd hc1 h1
  | eq => have heq := (DyadPos.cmp_eq_iff a b).mp hc1; subst heq; exact h2
  | lt => exact DyadPos.cmp_lt_trans hc1 h2

theorem DyadPos.cmp_lt_le_trans {a b c : DyadPos} (h1 : a.cmp b = .lt) (h2 : b.cmp c ≠ .gt) : a.cmp c = .lt := by
  cases hc2 : b.cmp c with
  | gt => exact absurd hc2 h2
  | eq => have heq := (DyadPos.cmp_eq_iff b c).mp hc2; subst heq; exact h1
  | lt => exact DyadPos.cmp_lt_trans h1 hc2

theorem DyadPos.cmp_add_right_le {a b c : DyadPos} (h : a.cmp b ≠ .gt) : (a.add c).cmp (b.add c) ≠ .gt := by
  rw [DyadPos.add_comm a c, DyadPos.add_comm b c, DyadPos.cmp_add_left]; exact h

theorem DyadPos.sub_sub_eq_sub_add {x a b : DyadPos} (h1 : x.cmp a = .gt) (h2 : (x.sub a).cmp b = .gt) :
    (x.sub a).sub b = x.sub (a.add b) := by
  have hgt : x.cmp (a.add b) = .gt := by rw [← DyadPos.cmp_sub_iff h1, h2]
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.cmp_gt_sub_eqv h2) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.cmp_gt_sub_eqv h1) (DyadInt.eqv_refl _)) ?_
  refine DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _) ?_
  refine DyadInt.eqv_trans (DyadInt.add_congr (DyadInt.eqv_refl _)
    (DyadInt.eqv_trans (DyadInt.eqv_symm (DyadInt.neg_add_eqv _ _)) (DyadInt.neg_congr (DyadInt.eqv_symm (DyadPos.add_eqv a b))))) ?_
  exact DyadInt.eqv_symm (DyadPos.cmp_gt_sub_eqv hgt)

theorem DyadPos.add_sub_right {a b c : DyadPos} (h : a.cmp c = .gt) : (a.add b).sub c = (a.sub c).add b := by
  have hgt : (a.add b).cmp c = .gt :=
    DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt h) (DyadPos.cmp_lt_add_right a b))
  apply DyadPos.add_left_cancel (a := c)
  have h1 : c.add ((a.add b).sub c) = a.add b := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
  have h2 : c.add (a.sub c) = a := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel h
  rw [h1, ← DyadPos.add_assoc, h2]

theorem DyadPos.sub_sub_right {y0 dx h : DyadPos} (h1 : y0.cmp h = .lt) (h2 : dx.cmp (h.sub y0) = .gt) :
    dx.sub (h.sub y0) = (y0.add dx).sub h := by
  have hh : y0.add (h.sub y0) = h := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt h1)
  have hgt : (y0.add dx).cmp h = .gt := by rw [← hh, DyadPos.cmp_add_left]; exact h2
  apply DyadPos.add_left_cancel (a := h)
  have hL : h.add ((y0.add dx).sub h) = y0.add dx := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
  have hR : (h.sub y0).add (dx.sub (h.sub y0)) = dx := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel h2
  rw [hL]; conv => lhs; arg 1; rw [← hh]
  rw [DyadPos.add_assoc, hR]

theorem DyadPos.sub_sub_inner {y0 dx h : DyadPos} (h1 : (y0.add dx).cmp h = .lt) :
    (h.sub y0).sub dx = h.sub (y0.add dx) := by
  have hy0 : h.cmp y0 = .gt :=
    DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_lt_add_right y0 dx) h1)
  have hgt : (h.sub y0).cmp dx = .gt := by
    rw [DyadPos.cmp_sub_iff hy0]; exact DyadPos.cmp_flip_lt_gt h1
  exact DyadPos.sub_sub_eq_sub_add hy0 hgt

-- =============================================================================
-- Exact `Seg`, `CanonicalSegs`, `PAHomeo`, & `evalPt` (Zero `Classical.choice`!)
-- =============================================================================

abbrev ABDrift := Int × Int
def abZero : ABDrift := (0, 0)
def abAdd (u v : ABDrift) : ABDrift := (u.1 + v.1, u.2 + v.2)
def abNeg (u : ABDrift) : ABDrift := (-u.1, -u.2)

structure Seg where
  dx       : DyadPos
  logSlope : Int
  deriving DecidableEq, Repr

def AdjacentDistinct : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ AdjacentDistinct (b :: rest)

def slopesOf (l : List Seg) : List Int := l.map (·.logSlope) ++ [0]
def CanonicalSegs (l : List Seg) : Prop := AdjacentDistinct (slopesOf l)

def mergeAdjAux (cur : Seg) : List Seg → List Seg
  | [] => [cur]
  | y :: rest =>
    if cur.logSlope = y.logSlope then mergeAdjAux ⟨cur.dx.add y.dx, cur.logSlope⟩ rest
    else cur :: mergeAdjAux y rest

def mergeAdj : List Seg → List Seg
  | [] => []
  | x :: rest => mergeAdjAux x rest

def dropTrailZero : List Seg → List Seg
  | [] => []
  | x :: xs =>
    match dropTrailZero xs with
    | [] => if x.logSlope = 0 then [] else [x]
    | ys => x :: ys

def simplifySegs (l : List Seg) : List Seg := dropTrailZero (mergeAdj l)

theorem mergeAdjAux_head_slope (cur : Seg) (rest : List Seg) :
    ∃ y ys, mergeAdjAux cur rest = y :: ys ∧ y.logSlope = cur.logSlope := by
  induction rest generalizing cur with
  | nil => exact ⟨cur, [], rfl, rfl⟩
  | cons z zs ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = z.logSlope
    · rw [if_pos h]; exact ih ⟨cur.dx.add z.dx, cur.logSlope⟩
    · rw [if_neg h]; exact ⟨cur, mergeAdjAux z zs, rfl, rfl⟩

theorem mergeAdjAux_adjDistinct (cur : Seg) (rest : List Seg) :
    AdjacentDistinct ((mergeAdjAux cur rest).map (·.logSlope)) := by
  induction rest generalizing cur with
  | nil => simp [mergeAdjAux, AdjacentDistinct]
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]; exact ih ⟨cur.dx.add y.dx, cur.logSlope⟩
    · rw [if_neg h]; simp only [List.map_cons]
      rcases mergeAdjAux_head_slope y ys with ⟨z, zs, hmz, hsz⟩
      have hrec := ih y; rw [hmz] at hrec ⊢; simp only [List.map_cons] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem mergeAdj_adjDistinct (l : List Seg) : AdjacentDistinct ((mergeAdj l).map (·.logSlope)) := by
  cases l with | nil => simp [mergeAdj, AdjacentDistinct] | cons x xs => exact mergeAdjAux_adjDistinct x xs

theorem dropTrailZero_head_eq {x : Seg} {xs : List Seg} {y : Seg} {ys : List Seg}
    (h : dropTrailZero (x :: xs) = y :: ys) : y = x := by
  unfold dropTrailZero at h
  cases hd : dropTrailZero xs with
  | nil =>
    rw [hd] at h; by_cases h0 : x.logSlope = 0
    · simp [h0] at h
    · simp [h0] at h; exact h.1.symm
  | cons z zs => rw [hd] at h; injection h with h1 _; exact h1.symm

theorem dropTrailZero_canonical (l : List Seg)
    (hadj : AdjacentDistinct (l.map (·.logSlope))) : CanonicalSegs (dropTrailZero l) := by
  induction l with
  | nil => simp [dropTrailZero, CanonicalSegs, slopesOf, AdjacentDistinct]
  | cons x xs ih =>
    have hadj_xs : AdjacentDistinct (xs.map (·.logSlope)) := by
      cases xs with | nil => trivial | cons _ _ => exact hadj.2
    have hrec := ih hadj_xs; unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil => by_cases h0 : x.logSlope = 0 <;> simp [h0, CanonicalSegs, slopesOf, AdjacentDistinct]
    | cons y ys =>
      rw [hd] at hrec
      have hne : x.logSlope ≠ y.logSlope := by
        cases xs with
        | nil => simp [dropTrailZero] at hd
        | cons z zs => have hyz : y = z := dropTrailZero_head_eq hd; subst hyz; exact hadj.1
      unfold CanonicalSegs slopesOf at hrec ⊢; simp only [List.map_cons, List.cons_append] at hrec ⊢
      exact ⟨hne, hrec⟩

theorem simplifySegs_canonical (l : List Seg) : CanonicalSegs (simplifySegs l) :=
  dropTrailZero_canonical (mergeAdj l) (mergeAdj_adjDistinct l)

theorem simplifySegs_of_canonical (l : List Seg) (hc : CanonicalSegs l) : simplifySegs l = l := by
  unfold simplifySegs
  have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
    intro xs; induction xs with
    | nil => intro _; trivial
    | cons u us ihu => cases us with | nil => intro _; trivial | cons _ _ => intro h; exact ⟨h.1, ihu h.2⟩
  have hmerg : ∀ xs : List Seg, AdjacentDistinct (xs.map (·.logSlope)) → mergeAdj xs = xs := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro ha; cases tl with
      | nil => rfl
      | cons b bs =>
        change (if a.logSlope = b.logSlope then _ else a :: mergeAdjAux b bs) = a :: b :: bs
        rw [if_neg ha.1]; exact congrArg (a :: ·) (ih ha.2)
  have hdrop : ∀ xs : List Seg, CanonicalSegs xs → dropTrailZero xs = xs := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro h; cases tl with
      | nil =>
        unfold CanonicalSegs slopesOf AdjacentDistinct at h
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
        unfold dropTrailZero; simp [dropTrailZero, h.1]
      | cons _ _ => unfold dropTrailZero; rw [ih h.2]
  rw [hmerg l (hstrip _ hc), hdrop l hc]

structure PAHomeo where
  segs      : List Seg
  canonical : CanonicalSegs segs

theorem PAHomeo.ext {g1 g2 : PAHomeo} (h : g1.segs = g2.segs) : g1 = g2 := by
  cases g1; cases g2; simp only at h; subst h; rfl

def PAHomeo.id   : PAHomeo := ⟨[], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xGen : PAHomeo := ⟨[⟨DyadPos.two, -1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.xInv : PAHomeo := ⟨[⟨DyadPos.one, 1⟩], by simp [CanonicalSegs, slopesOf, AdjacentDistinct]⟩
def PAHomeo.pieces (g : PAHomeo) : Nat := g.segs.length + 1

def invSegs (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale s.logSlope, -s.logSlope⟩)

def PAHomeo.inv (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (invSegs g.segs), simplifySegs_canonical _⟩

def PAHomeo.lift (g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (⟨DyadPos.one, 0⟩ :: g.segs), simplifySegs_canonical _⟩

def compAuxFuel : Nat → List Seg → List Seg → List Seg
  | 0, hs, gs => hs ++ gs
  | _, [], gs => gs
  | _, hs, [] => hs
  | fuel + 1, h :: hs, g :: gs =>
    let dyH := h.dx.scale h.logSlope
    match DyadPos.cmp dyH g.dx with
    | .lt =>
      let gRem : Seg := ⟨g.dx.sub dyH, g.logSlope⟩
      ⟨h.dx, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel hs (gRem :: gs)
    | .eq =>
      ⟨h.dx, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel hs gs
    | .gt =>
      let dxUsed := g.dx.scale (-h.logSlope)
      let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
      ⟨dxUsed, h.logSlope + g.logSlope⟩ :: compAuxFuel fuel (hRem :: hs) gs

def compAux (hs gs : List Seg) : List Seg := compAuxFuel (hs.length + gs.length) hs gs

/-- Exact Thompson-`F` composition `PAHomeo.comp h g` (`h.comp g`, applying `h` first then `g`: `x ↦ g(h(x))`). -/
def PAHomeo.comp (h g : PAHomeo) : PAHomeo :=
  ⟨simplifySegs (compAux h.segs g.segs), simplifySegs_canonical _⟩

def evalPtAux (segs : List Seg) (xRem : DyadPos) (yAcc : Option DyadPos) : DyadPos :=
  match segs with
  | [] => match yAcc with | none => xRem | some y => y.add xRem
  | seg :: rest =>
    match DyadPos.cmp xRem seg.dx with
    | .gt =>
      let dy := seg.dx.scale seg.logSlope
      let yAcc' := match yAcc with | none => some dy | some y => some (y.add dy)
      evalPtAux rest (xRem.sub seg.dx) yAcc'
    | _ =>
      let dy := xRem.scale seg.logSlope
      match yAcc with | none => dy | some y => y.add dy

def PAHomeo.evalPt (g : PAHomeo) (pt : DyadPos) : DyadPos := evalPtAux g.segs pt none

def segDelta (s : Seg) : DyadInt :=
  (DyadInt.ofDyadPos (s.dx.scale s.logSlope)).add (DyadInt.ofDyadPos s.dx).neg

def segsDelta (l : List Seg) : DyadInt :=
  l.foldl (fun acc s => acc.add (segDelta s)) DyadInt.zero

def PAHomeo.ab (g : PAHomeo) : ABDrift :=
  let ab0 : Int := match g.segs with | [] => 0 | s :: _ => s.logSlope
  (ab0, (segsDelta g.segs).toFloorInt)

def HasIntDelta (g : PAHomeo) : Prop :=
  ∃ z : Int, (segsDelta g.segs).eqv (DyadInt.ofInt z)

def optAddPos (a b : Option DyadPos) : Option DyadPos :=
  match a with
  | none => b
  | some x => match b with | none => some x | some y => some (x.add y)

def optAddRight (a : Option DyadPos) (b : DyadPos) : DyadPos :=
  match a with | none => b | some x => x.add b

def optScalePos (s : Int) : Option DyadPos → Option DyadPos
  | none => none
  | some d => some (d.scale s)

def optDyadInt : Option DyadPos → DyadInt
  | none => DyadInt.zero
  | some y => DyadInt.ofDyadPos y

theorem optAddPos_assoc (a b c : Option DyadPos) :
    optAddPos (optAddPos a b) c = optAddPos a (optAddPos b c) := by
  cases a <;> cases b <;> cases c <;> simp [optAddPos, DyadPos.add_assoc]

theorem optAddPos_none_right (a : Option DyadPos) : optAddPos a none = a := by
  cases a <;> rfl

theorem optAddRight_optAddPos (a b : Option DyadPos) (c : DyadPos) :
    optAddRight (optAddPos a b) c = optAddRight a (optAddRight b c) := by
  cases a <;> cases b <;> simp [optAddPos, optAddRight, DyadPos.add_assoc]

theorem optScalePos_add (a b : Option DyadPos) (s : Int) :
    optScalePos s (optAddPos a b) = optAddPos (optScalePos s a) (optScalePos s b) := by
  cases a <;> cases b <;> simp [optScalePos, optAddPos, DyadPos.scale_add]

theorem evalPtAux_yAcc_shift (segs : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      (DyadInt.ofDyadPos (evalPtAux segs x yAcc)).eqv
        ((optDyadInt yAcc).add (DyadInt.ofDyadPos (evalPtAux segs x none))) := by
  induction segs with
  | nil =>
    intro x yAcc; unfold evalPtAux optDyadInt
    cases yAcc with
    | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
    | some y => exact DyadPos.add_eqv y x
  | cons seg rest ih =>
    intro x yAcc; unfold evalPtAux
    cases DyadPos.cmp x seg.dx with
    | lt | eq =>
      cases yAcc with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
      | some y => exact DyadPos.add_eqv y (x.scale seg.logSlope)
    | gt =>
      dsimp only; let dy := seg.dx.scale seg.logSlope
      have hL := ih (x.sub seg.dx) (match yAcc with | none => some dy | some y => some (y.add dy))
      have hR := ih (x.sub seg.dx) (some dy)
      cases yAcc with
      | none => exact DyadInt.eqv_symm (DyadInt.add_zero_left_eqv _)
      | some y =>
        exact DyadInt.eqv_trans hL
          (DyadInt.eqv_trans (DyadInt.add_congr (DyadPos.add_eqv y dy) (DyadInt.eqv_refl _))
            (DyadInt.eqv_trans (DyadInt.add_assoc_eqv _ _ _)
              (DyadInt.add_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hR))))

theorem evalPtAux_yAcc_eq (segs : List Seg) (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux segs x yAcc = optAddRight yAcc (evalPtAux segs x none) := by
  apply DyadPos.eq_of_eqv
  have hsh := evalPtAux_yAcc_shift segs x yAcc
  cases yAcc with
  | none => exact DyadInt.eqv_trans hsh (DyadInt.add_zero_left_eqv _)
  | some y => exact DyadInt.eqv_trans hsh (DyadInt.eqv_symm (DyadPos.add_eqv y _))

theorem evalPtAux_same_slope_merge (dx1 dx2 : DyadPos) (s : Int) (rest : List Seg)
    (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux (⟨dx1.add dx2, s⟩ :: rest) x yAcc =
    evalPtAux (⟨dx1, s⟩ :: ⟨dx2, s⟩ :: rest) x yAcc := by
  unfold evalPtAux
  cases hc1 : DyadPos.cmp x dx1 with
  | lt =>
    have hlt_tot : x.cmp (dx1.add dx2) = .lt := DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right dx1 dx2)
    rw [hlt_tot]
  | eq =>
    have hlt_tot : x.cmp (dx1.add dx2) = .lt :=
      DyadPos.cmp_le_lt_trans (by rw [hc1]; intro c; cases c) (DyadPos.cmp_lt_add_right dx1 dx2)
    rw [hlt_tot]
  | gt =>
    dsimp only; rw [← DyadPos.cmp_sub_iff hc1]; conv => rhs; unfold evalPtAux
    cases hc2 : (x.sub dx1).cmp dx2 with
    | lt | eq =>
      dsimp only
      have hsub_add : (dx1.scale s).add ((x.sub dx1).scale s) = x.scale s := by
        rw [← DyadPos.scale_add, DyadPos.add_comm, DyadPos.sub_add_cancel hc1]
      cases yAcc with
      | none => exact hsub_add.symm
      | some y => dsimp only; rw [DyadPos.add_assoc, hsub_add]
    | gt =>
      dsimp only; rw [DyadPos.sub_sub_eq_sub_add hc1 hc2, DyadPos.scale_add]
      cases yAcc with | none => rfl | some y => dsimp only; rw [DyadPos.add_assoc]

theorem evalPtAux_mergeAdjAux (cur : Seg) (rest : List Seg) :
    ∀ x yAcc, evalPtAux (mergeAdjAux cur rest) x yAcc = evalPtAux (cur :: rest) x yAcc := by
  induction rest generalizing cur with
  | nil => intro _ _; rfl
  | cons y ys ih =>
    intro x yAcc; unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h, ih ⟨cur.dx.add y.dx, cur.logSlope⟩ x yAcc]
      cases cur; cases y; dsimp only at h; subst h; exact evalPtAux_same_slope_merge _ _ _ ys x yAcc
    · rw [if_neg h]; unfold evalPtAux
      cases DyadPos.cmp x cur.dx with | lt | eq => rfl | gt => exact ih y (x.sub cur.dx) _

theorem evalPtAux_mergeAdj (l : List Seg) (x : DyadPos) (yAcc : Option DyadPos) :
    evalPtAux (mergeAdj l) x yAcc = evalPtAux l x yAcc := by
  cases l with | nil => rfl | cons s rest => exact evalPtAux_mergeAdjAux s rest x yAcc

theorem evalPtAux_dropTrailZero (l : List Seg) :
    ∀ x yAcc, evalPtAux (dropTrailZero l) x yAcc = evalPtAux l x yAcc := by
  induction l with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x yAcc; unfold dropTrailZero
    cases hd : dropTrailZero rest with
    | nil =>
      have hnil : ∀ u acc, evalPtAux rest u acc = evalPtAux [] u acc := fun u acc => by rw [← ih u acc, hd]
      by_cases h0 : s.logSlope = 0
      · simp only [h0, ↓reduceIte]
        have htriv : evalPtAux (s :: rest) x yAcc = optAddRight yAcc x := by
          unfold evalPtAux
          cases hc : DyadPos.cmp x s.dx with
          | lt | eq => dsimp only; rw [h0, DyadPos.scale_zero]; cases yAcc <;> rfl
          | gt =>
            dsimp only; rw [hnil, h0, DyadPos.scale_zero]; unfold evalPtAux
            cases yAcc with
            | none => dsimp only; rw [DyadPos.add_comm, DyadPos.sub_add_cancel hc]; rfl
            | some y => dsimp only; rw [DyadPos.add_assoc, DyadPos.add_comm s.dx, DyadPos.sub_add_cancel hc]; rfl
        rw [htriv]; unfold evalPtAux; cases yAcc <;> rfl
      · simp only [h0, ↓reduceIte]; unfold evalPtAux
        cases DyadPos.cmp x s.dx with | lt | eq => rfl | gt => exact (hnil (x.sub s.dx) _).symm
    | cons y ys =>
      unfold evalPtAux
      cases DyadPos.cmp x s.dx with | lt | eq => rfl | gt => dsimp only; rw [← hd, ih]

theorem theorem_evalPtAux_simplifySegs (l : List Seg) (x : DyadPos) :
    evalPtAux (simplifySegs l) x none = evalPtAux l x none := by
  unfold simplifySegs; rw [evalPtAux_dropTrailZero, evalPtAux_mergeAdj]

theorem evalPtAux_compAuxFuel (fuel : Nat) :
    ∀ (hs gs : List Seg) (x : DyadPos) (yAcc : Option DyadPos),
      hs.length + gs.length ≤ fuel →
      evalPtAux (compAuxFuel fuel hs gs) x yAcc = evalPtAux gs (evalPtAux hs x none) yAcc := by
  induction fuel with
  | zero =>
    intro hs gs x yAcc hfl
    cases hs with
    | nil => cases gs with | nil => rfl | cons _ _ => simp at hfl
    | cons _ _ => simp at hfl
  | succ fuel ih =>
    intro hs gs x yAcc hfl
    cases hs with
    | nil => simp [compAuxFuel, evalPtAux]
    | cons h hs' =>
      cases gs with
      | nil =>
        change evalPtAux (h :: hs') x yAcc = evalPtAux [] (evalPtAux (h :: hs') x none) yAcc
        rw [evalPtAux_yAcc_eq]; cases yAcc <;> rfl
      | cons g gs' =>
        unfold compAuxFuel; dsimp only
        cases hcmp : (h.dx.scale h.logSlope).cmp g.dx with
        | lt =>
          dsimp only
          let dyH := h.dx.scale h.logSlope
          let gRem : Seg := ⟨g.dx.sub dyH, g.logSlope⟩
          have hgt_g : g.dx.cmp dyH = .gt := DyadPos.cmp_flip_lt_gt hcmp
          have hsplit_g : dyH.add gRem.dx = g.dx := by
            dsimp only [gRem]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_g
          have hmerge_g : ∀ u acc, evalPtAux (g :: gs') u acc = evalPtAux (⟨dyH, g.logSlope⟩ :: gRem :: gs') u acc := by
            intro u acc
            have hge : g = ⟨dyH.add gRem.dx, g.logSlope⟩ := by cases g; dsimp only at hsplit_g; congr 1; exact hsplit_g.symm
            conv => lhs; rw [hge]
            exact evalPtAux_same_slope_merge dyH gRem.dx g.logSlope gs' u acc
          rw [hmerge_g]
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp h.dx with
          | lt | eq =>
            dsimp only; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_scale x h.dx h.logSlope, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih hs' (gRem :: gs') (x.sub h.dx) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq hs' (x.sub h.dx) (some dyH)]; simp only [optAddRight]
            conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left dyH _, DyadPos.add_sub_left dyH _]; dsimp only; rw [DyadPos.scale_add_exp]
        | eq =>
          dsimp only
          have heq_g : h.dx.scale h.logSlope = g.dx := (DyadPos.cmp_eq_iff _ _).mp hcmp
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp h.dx with
          | lt | eq =>
            dsimp only; conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp g.dx = x.cmp h.dx := by rw [← heq_g]; exact DyadPos.cmp_scale x h.dx h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih hs' gs' (x.sub h.dx) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq hs' (x.sub h.dx) (some (h.dx.scale h.logSlope))]; simp only [optAddRight]
            rw [heq_g]; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left g.dx _, DyadPos.add_sub_left g.dx _]; dsimp only; rw [← heq_g, DyadPos.scale_add_exp]
        | gt =>
          dsimp only
          let dxUsed := g.dx.scale (-h.logSlope)
          let hRem : Seg := ⟨h.dx.sub dxUsed, h.logSlope⟩
          have hdx_sc : dxUsed.scale h.logSlope = g.dx := by
            dsimp only [dxUsed]; rw [DyadPos.scale_add_exp, show -h.logSlope + h.logSlope = 0 by omega, DyadPos.scale_zero]
          have hgt_h : h.dx.cmp dxUsed = .gt := by
            rw [← DyadPos.cmp_scale h.dx dxUsed h.logSlope, hdx_sc]; exact hcmp
          have hsplit_h : dxUsed.add hRem.dx = h.dx := by
            dsimp only [hRem]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_h
          have hmerge_h : evalPtAux (h :: hs') x none = evalPtAux (⟨dxUsed, h.logSlope⟩ :: hRem :: hs') x none := by
            have hhe : h = ⟨dxUsed.add hRem.dx, h.logSlope⟩ := by cases h; dsimp only at hsplit_h; congr 1; exact hsplit_h.symm
            conv => lhs; rw [hhe]
            exact evalPtAux_same_slope_merge dxUsed hRem.dx h.logSlope hs' x none
          rw [hmerge_h]
          conv => lhs; unfold evalPtAux
          conv => rhs; arg 2; unfold evalPtAux
          cases hx : x.cmp dxUsed with
          | lt | eq =>
            dsimp only; conv => rhs; unfold evalPtAux
            have hsc_cmp : (x.scale h.logSlope).cmp g.dx = x.cmp dxUsed := by rw [← hdx_sc]; exact DyadPos.cmp_scale x dxUsed h.logSlope
            rw [hsc_cmp, hx]; dsimp only; rw [DyadPos.scale_add_exp]
          | gt =>
            dsimp only
            rw [ih (hRem :: hs') gs' (x.sub dxUsed) _ (by simp at hfl ⊢; omega)]
            rw [evalPtAux_yAcc_eq (hRem :: hs') (x.sub dxUsed) (some (dxUsed.scale h.logSlope))]; simp only [optAddRight]
            rw [hdx_sc]; conv => rhs; unfold evalPtAux
            rw [DyadPos.cmp_gt_add_left g.dx _, DyadPos.add_sub_left g.dx _]; dsimp only
            have hsc2 : dxUsed.scale (h.logSlope + g.logSlope) = g.dx.scale g.logSlope := by rw [← DyadPos.scale_add_exp, hdx_sc]
            rw [hsc2]

theorem theorem_comp_evalPt (h g : PAHomeo) (x : DyadPos) :
    (PAHomeo.comp h g).evalPt x = g.evalPt (h.evalPt x) := by
  unfold PAHomeo.evalPt PAHomeo.comp compAux; dsimp only
  rw [theorem_evalPtAux_simplifySegs]
  exact evalPtAux_compAuxFuel (h.segs.length + g.segs.length) h.segs g.segs x none (Nat.le_refl _)

theorem evalPtAux_head_le (s : Seg) (rest : List Seg) (x : DyadPos) (hx : x.cmp s.dx ≠ .gt) :
    evalPtAux (s :: rest) x none = x.scale s.logSlope := by
  unfold evalPtAux; cases hc : x.cmp s.dx with | gt => exact absurd hc hx | lt | eq => rfl

theorem evalPtAux_head_gt (s : Seg) (rest : List Seg) (y : DyadPos) :
    evalPtAux (s :: rest) (s.dx.add y) none = (s.dx.scale s.logSlope).add (evalPtAux rest y none) := by
  conv => lhs; unfold evalPtAux
  rw [DyadPos.cmp_gt_add_left s.dx y, DyadPos.add_sub_left s.dx y]; dsimp only
  rw [evalPtAux_yAcc_eq rest y (some (s.dx.scale s.logSlope))]; rfl

theorem canonical_cons_tail {s : Seg} {rest : List Seg} (hc : CanonicalSegs (s :: rest)) : CanonicalSegs rest := by
  unfold CanonicalSegs slopesOf at hc ⊢
  cases rest with | nil => simp [AdjacentDistinct] | cons t ts => simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hc ⊢; exact hc.2

theorem canonical_cons_slope_ne_next {s t : Seg} {rest : List Seg} (hc : CanonicalSegs (s :: t :: rest)) : s.logSlope ≠ t.logSlope := by
  unfold CanonicalSegs slopesOf at hc; simp only [List.map_cons, List.cons_append, AdjacentDistinct] at hc; exact hc.1

theorem canonical_singleton_ne_zero {s : Seg} (hc : CanonicalSegs [s]) : s.logSlope ≠ 0 := by
  unfold CanonicalSegs slopesOf at hc; simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, AdjacentDistinct] at hc; exact hc.1

theorem canonical_eq_of_evalPtAux (l1 l2 : List Seg)
    (hc1 : CanonicalSegs l1) (hc2 : CanonicalSegs l2)
    (heq : ∀ x : DyadPos, evalPtAux l1 x none = evalPtAux l2 x none) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons s2 r2 =>
      have hs0 : s2.logSlope = 0 := by
        have h := heq s2.dx; simp only [evalPtAux, DyadPos.cmp_self_eq] at h
        have hsc : s2.dx.scale 0 = s2.dx.scale s2.logSlope := by rw [DyadPos.scale_zero]; exact h
        exact (DyadPos.scale_inj hsc).symm
      cases r2 with
      | nil => exact absurd hs0 (canonical_singleton_ne_zero hc2)
      | cons t2 r2' =>
        have hne := canonical_cons_slope_ne_next hc2
        have h := heq (s2.dx.add t2.dx)
        rw [evalPtAux_head_gt, evalPtAux_head_le t2 r2' t2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
        simp only [evalPtAux] at h; rw [hs0, DyadPos.scale_zero] at h
        have ht : t2.dx = t2.dx.scale t2.logSlope := DyadPos.add_left_cancel h
        have ht0 : t2.logSlope = 0 := by
          have : t2.dx.scale 0 = t2.dx.scale t2.logSlope := by rw [DyadPos.scale_zero]; exact ht
          exact (DyadPos.scale_inj this).symm
        exact absurd (hs0.trans ht0.symm) hne
  | cons s1 r1 ih =>
    cases l2 with
    | nil =>
      have hs0 : s1.logSlope = 0 := by
        have h := heq s1.dx; simp only [evalPtAux, DyadPos.cmp_self_eq] at h
        have hsc : s1.dx.scale s1.logSlope = s1.dx.scale 0 := by rw [DyadPos.scale_zero]; exact h
        exact DyadPos.scale_inj hsc
      cases r1 with
      | nil => exact absurd hs0 (canonical_singleton_ne_zero hc1)
      | cons t1 r1' =>
        have hne := canonical_cons_slope_ne_next hc1
        have h := heq (s1.dx.add t1.dx)
        rw [evalPtAux_head_gt, evalPtAux_head_le t1 r1' t1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
        simp only [evalPtAux] at h; rw [hs0, DyadPos.scale_zero] at h
        have ht : t1.dx.scale t1.logSlope = t1.dx := DyadPos.add_left_cancel h
        have ht0 : t1.logSlope = 0 := by
          have : t1.dx.scale t1.logSlope = t1.dx.scale 0 := by rw [DyadPos.scale_zero]; exact ht
          exact DyadPos.scale_inj this
        exact absurd (hs0.trans ht0.symm) hne
    | cons s2 r2 =>
      have hslope : s1.logSlope = s2.logSlope := by
        cases hcmp : s1.dx.cmp s2.dx with
        | lt | eq =>
          have h1 := evalPtAux_head_le s1 r1 s1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
          have h2 := evalPtAux_head_le s2 r2 s1.dx (by rw [hcmp]; intro c; cases c)
          have h := heq s1.dx; rw [h1, h2] at h; exact DyadPos.scale_inj h
        | gt =>
          have h1 := evalPtAux_head_le s1 r1 s2.dx (by rw [DyadPos.cmp_flip_gt_lt hcmp]; intro c; cases c)
          have h2 := evalPtAux_head_le s2 r2 s2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
          have h := heq s2.dx; rw [h1, h2] at h; exact DyadPos.scale_inj h
      have hdx : s1.dx = s2.dx := by
        cases hcmp : s1.dx.cmp s2.dx with
        | eq => exact (DyadPos.cmp_eq_iff s1.dx s2.dx).mp hcmp
        | lt =>
          exfalso; have hgt := DyadPos.cmp_flip_lt_gt hcmp
          let gap := s2.dx.sub s1.dx
          have hsum : s1.dx.add gap = s2.dx := by dsimp only [gap]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt
          cases r1 with
          | nil =>
            have hne := canonical_singleton_ne_zero hc1
            have h := heq s2.dx
            rw [← hsum, evalPtAux_head_gt, show evalPtAux [] gap none = gap from rfl] at h
            rw [hsum, evalPtAux_head_le s2 r2 s2.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
            rw [← hsum, DyadPos.scale_add, ← hslope] at h
            have hgap := DyadPos.add_left_cancel h
            exact hne (DyadPos.scale_inj (by rw [DyadPos.scale_zero]; exact hgap)).symm
          | cons t1 r1' =>
            have hne := canonical_cons_slope_ne_next hc1
            let d := match gap.cmp t1.dx with | .gt => t1.dx | _ => gap
            have hd_le_t1 : d.cmp t1.dx ≠ .gt := by
              dsimp only [d]; cases hgt1 : gap.cmp t1.dx with
              | gt => rw [DyadPos.cmp_self_eq]; intro c; cases c
              | lt | eq => rw [hgt1]; intro c; cases c
            have hd_le_gap : d.cmp gap ≠ .gt := by
              dsimp only [d]; cases hgt1 : gap.cmp t1.dx with
              | gt => rw [DyadPos.cmp_flip_gt_lt hgt1]; intro c; cases c
              | lt | eq => rw [DyadPos.cmp_self_eq]; intro c; cases c
            have hxd_le : (s1.dx.add d).cmp s2.dx ≠ .gt := by
              rw [← hsum, DyadPos.add_comm s1.dx d, DyadPos.add_comm s1.dx gap]; exact DyadPos.cmp_add_right_le hd_le_gap
            have h := heq (s1.dx.add d)
            rw [evalPtAux_head_gt, evalPtAux_head_le t1 r1' d hd_le_t1,
                evalPtAux_head_le s2 r2 (s1.dx.add d) hxd_le, DyadPos.scale_add, ← hslope] at h
            exact hne (DyadPos.scale_inj (DyadPos.add_left_cancel h)).symm
        | gt =>
          exfalso; let gap := s1.dx.sub s2.dx
          have hsum : s2.dx.add gap = s1.dx := by dsimp only [gap]; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hcmp
          cases r2 with
          | nil =>
            have hne := canonical_singleton_ne_zero hc2
            have h := heq s1.dx
            rw [evalPtAux_head_le s1 r1 s1.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)] at h
            rw [← hsum, evalPtAux_head_gt, show evalPtAux [] gap none = gap from rfl] at h
            rw [DyadPos.scale_add, hslope] at h
            have hgap := DyadPos.add_left_cancel h
            exact hne (DyadPos.scale_inj (by rw [DyadPos.scale_zero]; exact hgap))
          | cons t2 r2' =>
            have hne := canonical_cons_slope_ne_next hc2
            let d := match gap.cmp t2.dx with | .gt => t2.dx | _ => gap
            have hd_le_t2 : d.cmp t2.dx ≠ .gt := by
              dsimp only [d]; cases hgt2 : gap.cmp t2.dx with
              | gt => rw [DyadPos.cmp_self_eq]; intro c; cases c
              | lt | eq => rw [hgt2]; intro c; cases c
            have hd_le_gap : d.cmp gap ≠ .gt := by
              dsimp only [d]; cases hgt2 : gap.cmp t2.dx with
              | gt => rw [DyadPos.cmp_flip_gt_lt hgt2]; intro c; cases c
              | lt | eq => rw [DyadPos.cmp_self_eq]; intro c; cases c
            have hxd_le : (s2.dx.add d).cmp s1.dx ≠ .gt := by
              rw [← hsum, DyadPos.add_comm s2.dx d, DyadPos.add_comm s2.dx gap]; exact DyadPos.cmp_add_right_le hd_le_gap
            have h := heq (s2.dx.add d)
            rw [evalPtAux_head_le s1 r1 (s2.dx.add d) hxd_le,
                evalPtAux_head_gt, evalPtAux_head_le t2 r2' d hd_le_t2, DyadPos.scale_add, hslope] at h
            exact hne (DyadPos.scale_inj (DyadPos.add_left_cancel h))
      have hs_eq : s1 = s2 := by cases s1; cases s2; dsimp only at hdx hslope; rw [hdx, hslope]
      subst hs_eq; congr 1
      apply ih r2 (canonical_cons_tail hc1) (canonical_cons_tail hc2)
      intro y; have h := heq (s1.dx.add y); rw [evalPtAux_head_gt, evalPtAux_head_gt] at h
      exact DyadPos.add_left_cancel h

theorem theorem_pa_ext_of_evalPt (f g : PAHomeo) (h : ∀ x : DyadPos, f.evalPt x = g.evalPt x) : f = g :=
  PAHomeo.ext (canonical_eq_of_evalPtAux f.segs g.segs f.canonical g.canonical h)

theorem theorem_pa_comp_assoc (f g h : PAHomeo) :
    PAHomeo.comp (PAHomeo.comp f g) h = PAHomeo.comp f (PAHomeo.comp g h) := by
  apply theorem_pa_ext_of_evalPt; intro x; simp only [theorem_comp_evalPt]

theorem theorem_pa_comp_id_left (g : PAHomeo) : PAHomeo.comp PAHomeo.id g = g := by
  apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt]; rfl

theorem theorem_pa_comp_id_right (g : PAHomeo) : PAHomeo.comp g PAHomeo.id = g := by
  apply theorem_pa_ext_of_evalPt; intro x; rw [theorem_comp_evalPt]; rfl

-- =============================================================================
-- Width/Height Sums, Geometric Sums, `shiftSegs`, `expandAffineRepeatAux`, & `SegSLP`
-- =============================================================================

def headSlope : List Seg → Int
  | [] => 0
  | s :: _ => s.logSlope

theorem headSlope_mergeAdj (l : List Seg) : headSlope (mergeAdj l) = headSlope l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    rcases mergeAdjAux_head_slope x xs with ⟨y, ys, hEq, hs⟩
    change headSlope (mergeAdjAux x xs) = x.logSlope; rw [hEq]; exact hs

theorem headSlope_dropTrailZero (l : List Seg) : headSlope (dropTrailZero l) = headSlope l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    cases hd : dropTrailZero (x :: xs) with
    | nil =>
      unfold dropTrailZero at hd
      cases hxs : dropTrailZero xs with
      | nil =>
        rw [hxs] at hd
        by_cases h0 : x.logSlope = 0 <;> simp [headSlope, h0] at hd ⊢
      | cons _ _ => rw [hxs] at hd; cases hd
    | cons y ys => have hy : y = x := dropTrailZero_head_eq hd; subst hy; rfl

theorem headSlope_simplifySegs (l : List Seg) : headSlope (simplifySegs l) = headSlope l := by
  unfold simplifySegs; rw [headSlope_dropTrailZero, headSlope_mergeAdj]

def segsOptWidth : List Seg → Option DyadPos
  | [] => none
  | s :: rest => optAddPos (some s.dx) (segsOptWidth rest)

def segsOptHeight : List Seg → Option DyadPos
  | [] => none
  | s :: rest => optAddPos (some (s.dx.scale s.logSlope)) (segsOptHeight rest)

theorem segsOptWidth_none_iff (l : List Seg) : segsOptWidth l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptWidth]
  | cons s rest =>
    simp only [segsOptWidth, List.cons_ne_nil, iff_false]
    cases segsOptWidth rest <;> intro h <;> cases h

theorem segsOptHeight_none_iff (l : List Seg) : segsOptHeight l = none ↔ l = [] := by
  cases l with
  | nil => simp [segsOptHeight]
  | cons s rest =>
    simp only [segsOptHeight, List.cons_ne_nil, iff_false]
    cases segsOptHeight rest <;> intro h <;> cases h

theorem segsOptWidth_some_of_ne_nil {l : List Seg} (hne : l ≠ []) : ∃ w, segsOptWidth l = some w := by
  cases hw : segsOptWidth l with
  | some w => exact ⟨w, rfl⟩
  | none => exact absurd ((segsOptWidth_none_iff l).mp hw) hne

theorem segsOptHeight_some_of_ne_nil {l : List Seg} (hne : l ≠ []) : ∃ h, segsOptHeight l = some h := by
  cases hh : segsOptHeight l with
  | some h => exact ⟨h, rfl⟩
  | none => exact absurd ((segsOptHeight_none_iff l).mp hh) hne

theorem segsOptWidth_append (l1 l2 : List Seg) :
    segsOptWidth (l1 ++ l2) = optAddPos (segsOptWidth l1) (segsOptWidth l2) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, segsOptWidth, ih, optAddPos_assoc]

theorem segsOptHeight_append (l1 l2 : List Seg) :
    segsOptHeight (l1 ++ l2) = optAddPos (segsOptHeight l1) (segsOptHeight l2) := by
  induction l1 with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, segsOptHeight, ih, optAddPos_assoc]

def shiftSegs (da db : Int) (l : List Seg) : List Seg :=
  l.map (fun s => ⟨s.dx.scale da, s.logSlope + db⟩)

theorem shiftSegs_append (da db : Int) (l1 l2 : List Seg) :
    shiftSegs da db (l1 ++ l2) = shiftSegs da db l1 ++ shiftSegs da db l2 := List.map_append

theorem shiftSegs_zero (l : List Seg) : shiftSegs 0 0 l = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, Int.add_zero] at ih ⊢
    cases s with | mk dx sl => cases dx; simp [DyadPos.scale]

theorem shiftSegs_comp (da1 db1 da2 db2 : Int) (l : List Seg) :
    shiftSegs da1 db1 (shiftSegs da2 db2 l) = shiftSegs (da1 + da2) (db1 + db2) l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    unfold shiftSegs at ih ⊢; simp only [List.map_cons, ih, DyadPos.scale_add_exp]
    congr 1; congr 1
    · congr 1; omega
    · omega

theorem segsOptWidth_shiftSegs (da db : Int) (l : List Seg) :
    segsOptWidth (shiftSegs da db l) = optScalePos da (segsOptWidth l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, segsOptWidth] at ih ⊢
    rw [ih, optScalePos_add]; rfl

theorem segsOptHeight_shiftSegs (da db : Int) (l : List Seg) :
    segsOptHeight (shiftSegs da db l) = optScalePos (da + db) (segsOptHeight l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, segsOptHeight] at ih ⊢
    rw [ih, optScalePos_add]; congr 1
    simp only [optScalePos, DyadPos.scale_add_exp]; congr 2; omega

theorem evalPtAux_append_split (l1 l2 : List Seg) :
    ∀ (x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux (l1 ++ l2) x yAcc =
      match segsOptWidth l1 with
      | none => evalPtAux l2 x yAcc
      | some w1 =>
        match x.cmp w1 with
        | .gt => evalPtAux l2 (x.sub w1) (optAddPos yAcc (segsOptHeight l1))
        | _   => evalPtAux l1 x yAcc := by
  induction l1 with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x yAcc
    simp only [List.cons_append, segsOptWidth, segsOptHeight]
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr; subst hnil
      simp only [segsOptHeight, optAddPos, List.nil_append]
      conv => lhs; unfold evalPtAux
      cases hc : x.cmp s.dx with
      | lt | eq => simp [evalPtAux, hc]
      | gt => cases yAcc <;> rfl
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hr
      obtain ⟨hrest, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [hhr, optAddPos]
      conv => lhs; unfold evalPtAux
      cases hc1 : x.cmp s.dx with
      | lt =>
        have hlt_tot : x.cmp (s.dx.add wr) = .lt := DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right s.dx wr)
        rw [hlt_tot]; unfold evalPtAux; rw [hc1]
      | eq =>
        have hlt_tot : x.cmp (s.dx.add wr) = .lt :=
          DyadPos.cmp_le_lt_trans (by rw [hc1]; intro c; cases c) (DyadPos.cmp_lt_add_right s.dx wr)
        rw [hlt_tot]; unfold evalPtAux; rw [hc1]
      | gt =>
        dsimp only; rw [ih (x.sub s.dx) _, hr, ← DyadPos.cmp_sub_iff hc1]; dsimp only
        cases hc2 : (x.sub s.dx).cmp wr with
        | lt | eq =>
          dsimp only; conv => rhs; unfold evalPtAux
          rw [hc1]
        | gt =>
          dsimp only; rw [DyadPos.sub_sub_eq_sub_add hc1 hc2, hhr]
          cases yAcc <;> simp [optAddPos, DyadPos.add_assoc]

theorem evalPtAux_at_width (l : List Seg) :
    ∀ (w h : DyadPos), segsOptWidth l = some w → segsOptHeight l = some h →
      evalPtAux l w none = h := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w h hw hh
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      rw [evalPtAux_head_le s [] s.dx (by rw [DyadPos.cmp_self_eq]; intro c; cases c)]
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hwr
      obtain ⟨hr, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [segsOptWidth, segsOptHeight, hwr, hhr, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      rw [evalPtAux_head_gt, ih wr hr hwr hhr]

theorem evalPtAux_le_height (l : List Seg) :
    ∀ (w h x : DyadPos), segsOptWidth l = some w → segsOptHeight l = some h →
      x.cmp w ≠ .gt → (evalPtAux l x none).cmp h ≠ .gt := by
  induction l with
  | nil => intro _ _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w h x hw hh hle
    unfold evalPtAux
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, segsOptHeight, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      cases hc : x.cmp s.dx with
      | gt => exact absurd hc hle
      | lt | eq => dsimp only; rw [DyadPos.cmp_scale x s.dx s.logSlope, hc]; intro c; cases c
    | some wr =>
      have hne : rest ≠ [] := fun h0 => by subst h0; simp [segsOptWidth] at hwr
      obtain ⟨hr, hhr⟩ := segsOptHeight_some_of_ne_nil hne
      simp only [segsOptWidth, segsOptHeight, hwr, hhr, optAddPos] at hw hh
      injection hw with hw'; injection hh with hh'; subst hw'; subst hh'
      cases hc : x.cmp s.dx with
      | lt | eq =>
        dsimp only
        have h1 : (x.scale s.logSlope).cmp (s.dx.scale s.logSlope) ≠ .gt := by
          rw [DyadPos.cmp_scale, hc]; intro c; cases c
        have hlt := DyadPos.cmp_le_lt_trans h1 (DyadPos.cmp_lt_add_right (s.dx.scale s.logSlope) hr)
        rw [hlt]; intro c; cases c
      | gt =>
        dsimp only
        have hle' : (x.sub s.dx).cmp wr ≠ .gt := by rw [DyadPos.cmp_sub_iff hc]; exact hle
        rw [evalPtAux_yAcc_eq rest (x.sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        have hrec := ih wr hr (x.sub s.dx) hwr hhr hle'
        rw [DyadPos.add_comm (s.dx.scale s.logSlope), DyadPos.add_comm (s.dx.scale s.logSlope)]
        exact DyadPos.cmp_add_right_le hrec

theorem evalPtAux_shiftSegs_inRange (da db : Int) (l : List Seg) :
    ∀ (w x : DyadPos) (yAcc : Option DyadPos),
      segsOptWidth l = some w → x.cmp (w.scale da) ≠ .gt →
      evalPtAux (shiftSegs da db l) x yAcc =
      optAddRight yAcc ((evalPtAux l (x.scale (-da)) none).scale (da + db)) := by
  induction l with
  | nil => intro _ _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w x yAcc hw hle
    change evalPtAux (⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest) x yAcc = _
    conv => lhs; unfold evalPtAux
    conv => rhs; arg 2; arg 1; unfold evalPtAux
    have hcmp : x.cmp (s.dx.scale da) = (x.scale (-da)).cmp s.dx := by
      have h := DyadPos.cmp_scale x (s.dx.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at h
      exact h.symm
    rw [hcmp]
    cases hc : (x.scale (-da)).cmp s.dx with
    | lt | eq =>
      dsimp only
      rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp,
          show -da + (s.logSlope + (da + db)) = s.logSlope + db by omega]
      cases yAcc <;> rfl
    | gt =>
      dsimp only
      have hgt_orig : x.cmp (s.dx.scale da) = .gt := by rw [hcmp, hc]
      cases hwr : segsOptWidth rest with
      | none =>
        exfalso; simp only [segsOptWidth, hwr, optAddPos] at hw
        injection hw with hweq; subst hweq; exact hle hgt_orig
      | some wr =>
        simp only [segsOptWidth, hwr, optAddPos] at hw
        injection hw with hweq; subst hweq
        have hsub : (x.sub (s.dx.scale da)).scale (-da) = (x.scale (-da)).sub s.dx := by
          rw [← DyadPos.sub_scale hgt_orig (-da), DyadPos.scale_add_exp,
              show da + -da = 0 by omega, DyadPos.scale_zero]
        have hle_rest : (x.sub (s.dx.scale da)).cmp (wr.scale da) ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hgt_orig, ← DyadPos.scale_add]; exact hle
        rw [ih wr (x.sub (s.dx.scale da)) _ hwr hle_rest, hsub]
        rw [evalPtAux_yAcc_eq rest ((x.scale (-da)).sub s.dx) (some (s.dx.scale s.logSlope))]
        simp only [optAddRight]
        rw [DyadPos.scale_add, DyadPos.scale_add_exp, DyadPos.scale_add_exp,
            show s.logSlope + (da + db) = da + (s.logSlope + db) by omega]
        cases yAcc with
        | none => rfl
        | some y => simp only [DyadPos.add_assoc]

theorem evalPtAux_none_strictMono (segs : List Seg) :
    ∀ {x1 x2 : DyadPos}, (DyadInt.ofDyadPos x1).lt (DyadInt.ofDyadPos x2) →
      (DyadInt.ofDyadPos (evalPtAux segs x1 none)).lt (DyadInt.ofDyadPos (evalPtAux segs x2 none)) := by
  induction segs with
  | nil => intro _ _ h; exact h
  | cons seg rest ih =>
    intro x1 x2 hlt; unfold evalPtAux
    have hlt_sc : ∀ {a b : DyadPos}, (DyadInt.ofDyadPos a).lt (DyadInt.ofDyadPos b) →
        (DyadInt.ofDyadPos (a.scale seg.logSlope)).lt (DyadInt.ofDyadPos (b.scale seg.logSlope)) :=
      fun hab => DyadInt.scale_lt seg.logSlope hab
    cases hc1 : DyadPos.cmp x1 seg.dx <;> cases hc2 : DyadPos.cmp x2 seg.dx
    · exact hlt_sc hlt
    · exact hlt_sc hlt
    · dsimp only
      have hsh := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have h1 := hlt_sc ((DyadPos.cmp_lt_iff_dyadInt_lt x1 seg.dx).mp hc1)
      have h2 := DyadInt.lt_congr
        (DyadInt.add_zero_right_eqv (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)))
        (DyadInt.eqv_refl _)
        (DyadInt.add_lt_add_left (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope))
          (DyadInt.zero_lt_ofDyadPos (evalPtAux rest (x2.sub seg.dx) none)))
      exact DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm hsh) (DyadInt.lt_trans h1 h2)
    · exfalso; have hcontra := DyadInt.lt_trans hlt (DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1)) ((DyadPos.cmp_lt_iff_dyadInt_lt x2 seg.dx).mp hc2))
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x1.exp (Int.le_refl _) (Int.le_refl _); omega
    · exfalso; have hcontra := DyadInt.lt_congr (DyadInt.eqv_refl _) (DyadInt.eqv_trans (DyadPos.cmp_eq_eqv hc2) (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1))) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x1.exp (Int.le_refl _) (Int.le_refl _); omega
    · dsimp only
      have hsh := evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))
      have h2 := DyadInt.lt_congr
        (DyadInt.add_zero_right_eqv (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope)))
        (DyadInt.eqv_refl _)
        (DyadInt.add_lt_add_left (DyadInt.ofDyadPos (seg.dx.scale seg.logSlope))
          (DyadInt.zero_lt_ofDyadPos (evalPtAux rest (x2.sub seg.dx) none)))
      exact DyadInt.lt_congr (DyadInt.scale_congr seg.logSlope (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc1))) (DyadInt.eqv_symm hsh) h2
    · exfalso; have hcontra := DyadInt.lt_trans (DyadInt.lt_trans ((DyadPos.cmp_lt_iff_dyadInt_lt x2 seg.dx).mp hc2) ((DyadPos.cmp_gt_iff_dyadInt_lt x1 seg.dx).mp hc1)) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x2.exp (Int.le_refl _) (Int.le_refl _); omega
    · exfalso; have hcontra := DyadInt.lt_trans (DyadInt.lt_congr (DyadInt.eqv_symm (DyadPos.cmp_eq_eqv hc2)) (DyadInt.eqv_refl _) ((DyadPos.cmp_gt_iff_dyadInt_lt x1 seg.dx).mp hc1)) hlt
      rw [DyadInt.lt_iff_common] at hcontra; have := hcontra x2.exp (Int.le_refl _) (Int.le_refl _); omega
    · dsimp only
      have hsub_lt : (DyadInt.ofDyadPos (x1.sub seg.dx)).lt (DyadInt.ofDyadPos (x2.sub seg.dx)) :=
        DyadInt.lt_congr
          (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.cmp_gt_sub_eqv hc1)))
          (DyadInt.eqv_trans (DyadInt.add_comm_eqv _ _) (DyadInt.eqv_symm (DyadPos.cmp_gt_sub_eqv hc2)))
          (DyadInt.add_lt_add_left (DyadInt.ofDyadPos seg.dx).neg hlt)
      exact DyadInt.lt_congr
        (DyadInt.eqv_symm (evalPtAux_yAcc_shift rest (x1.sub seg.dx) (some (seg.dx.scale seg.logSlope))))
        (DyadInt.eqv_symm (evalPtAux_yAcc_shift rest (x2.sub seg.dx) (some (seg.dx.scale seg.logSlope))))
        (DyadInt.add_lt_add_left _ (ih hsub_lt))

theorem theorem_pa_evalPt_strictMono (g : PAHomeo) {x1 x2 : DyadPos} (h : x1.cmp x2 = .lt) :
    (g.evalPt x1).cmp (g.evalPt x2) = .lt :=
  (DyadPos.cmp_lt_iff_dyadInt_lt _ _).mpr
    (evalPtAux_none_strictMono g.segs ((DyadPos.cmp_lt_iff_dyadInt_lt x1 x2).mp h))

-- =============================================================================
-- Exact Geometric Sums & Binary-Lifting Copy Search (`O(log2(reps + 1))`)
-- =============================================================================

def expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, n + 1 => ⟨dx0.scale ((j : Int) * a), s0 + (j : Int) * b⟩ :: expandGeomRunAux dx0 a s0 b (j + 1) n

def expandAffineRepeatAux (base : List Seg) (a b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, n + 1 => shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) n

def geomSumSpec (w : DyadPos) (step : Int) : Nat → Option DyadPos
  | 0 => none
  | n + 1 => optAddPos (geomSumSpec w step n) (some (w.scale ((n : Int) * step)))

theorem geomSumSpec_some_of_pos (w : DyadPos) (step : Int) {n : Nat} (hn : 1 ≤ n) :
    ∃ d, geomSumSpec w step n = some d := by
  cases n with
  | zero => omega
  | succ m =>
    unfold geomSumSpec
    cases geomSumSpec w step m with
    | none => exact ⟨w.scale ((m : Int) * step), rfl⟩
    | some d => exact ⟨d.add (w.scale ((m : Int) * step)), rfl⟩

theorem geomSumSpec_scale (w : DyadPos) (step s : Int) (n : Nat) :
    geomSumSpec (w.scale s) step n = optScalePos s (geomSumSpec w step n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geomSumSpec, ih, optScalePos_add]; congr 1
    simp only [optScalePos, DyadPos.scale_add_exp]; congr 1; congr 1; omega

theorem geomSumSpec_add (w : DyadPos) (step : Int) (m k : Nat) :
    geomSumSpec w step (m + k) =
    optAddPos (geomSumSpec w step m) (optScalePos ((m : Int) * step) (geomSumSpec w step k)) := by
  induction k with
  | zero => simp [geomSumSpec, optScalePos, optAddPos_none_right]
  | succ k ih =>
    have hmk : m + (k + 1) = (m + k) + 1 := by omega
    rw [hmk]; simp only [geomSumSpec, ih, optScalePos_add, optAddPos_assoc]
    congr 1; simp only [optScalePos, DyadPos.scale_add_exp]; congr 3; congr 1
    rw [Int.natCast_add, Int.add_mul]; omega

def pow2GeomSum (w : DyadPos) (step : Int) : Nat → DyadPos
  | 0 => w
  | j + 1 =>
    let half := pow2GeomSum w step j
    half.add (half.scale (((2 ^ j : Nat) : Int) * step))

theorem pow2GeomSum_eq_spec (w : DyadPos) (step : Int) (j : Nat) :
    some (pow2GeomSum w step j) = geomSumSpec w step (2 ^ j) := by
  induction j with
  | zero => simp [pow2GeomSum, geomSumSpec, DyadPos.scale_zero, optAddPos]
  | succ j ih =>
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [h2, geomSumSpec_add, ← ih]; rfl

def dyadGeomSumAux (w : DyadPos) (step : Int) : Nat → Nat → DyadPos → Nat → Option DyadPos
  | 0, _, _, _ => none
  | fuel + 1, n, curPow, curShift =>
    if n = 0 then none
    else
      let rest := dyadGeomSumAux w step fuel (n / 2) (curPow.add (curPow.scale ((curShift : Int) * step))) (2 * curShift)
      if n % 2 = 1 then optAddPos (some curPow) (optScalePos ((curShift : Int) * step) rest)
      else rest

def dyadGeomSum (w : DyadPos) (step : Int) (n : Nat) : Option DyadPos :=
  dyadGeomSumAux w step (log2Nat n + 2) n w 1

theorem dyadGeomSumAux_eq_spec (w : DyadPos) (step : Int) (fuel : Nat) :
    ∀ (n j : Nat), log2Nat n + 1 ≤ fuel →
      dyadGeomSumAux w step fuel n (pow2GeomSum w step j) (2 ^ j) = geomSumSpec w step (n * 2 ^ j) := by
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro n j hfl; unfold dyadGeomSumAux
    by_cases hn0 : n = 0
    · subst hn0; simp [geomSumSpec]
    · simp only [hn0, ↓reduceIte]
      have hnext_pow : (pow2GeomSum w step j).add ((pow2GeomSum w step j).scale (((2 ^ j : Nat) : Int) * step)) =
                       pow2GeomSum w step (j + 1) := rfl
      have hnext_2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hn1 : n = 1
      · subst hn1
        have hzero : dyadGeomSumAux w step fuel 0 (pow2GeomSum w step (j + 1)) (2 ^ (j + 1)) = none := by
          cases fuel <;> simp [dyadGeomSumAux]
        rw [hnext_pow, hnext_2, hzero]; simp only [Nat.one_mul, ↓reduceIte, optScalePos, optAddPos_none_right]
        exact pow2GeomSum_eq_spec w step j
      · have hge2 : 2 ≤ n := by omega
        have hfl' : log2Nat (n / 2) + 1 ≤ fuel := by rw [log2Nat_step hge2] at hfl; omega
        rw [hnext_pow, hnext_2, ih (n / 2) (j + 1) hfl']
        have hdivmod : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        by_cases hodd : n % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hsplit : n * 2 ^ j = 2 ^ j + (n / 2) * 2 ^ (j + 1) := by
            conv => lhs; rw [hdivmod, hodd]
            rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc,
                Nat.mul_comm (n / 2) 2, Nat.add_comm]
          rw [hsplit, geomSumSpec_add, ← pow2GeomSum_eq_spec w step j]
        · simp only [hodd, ↓reduceIte]
          have hev : n % 2 = 0 := by omega
          have hsplit : n * 2 ^ j = (n / 2) * 2 ^ (j + 1) := by
            conv => lhs; rw [hdivmod, hev, Nat.add_zero]
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm (n / 2) 2]
          rw [hsplit]

theorem dyadGeomSum_eq_spec (w : DyadPos) (step : Int) (n : Nat) :
    dyadGeomSum w step n = geomSumSpec w step n := by
  unfold dyadGeomSum
  simpa [pow2GeomSum] using dyadGeomSumAux_eq_spec w step (log2Nat n + 2) n 0 (by omega)

theorem segsOptWidth_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    segsOptWidth (expandAffineRepeatAux base a b j n) =
    match segsOptWidth base with
    | none => none
    | some w => optScalePos ((j : Int) * a) (geomSumSpec w a n) := by
  induction n generalizing j with
  | zero => cases segsOptWidth base <;> rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [segsOptWidth_append, segsOptWidth_shiftSegs, ih (j + 1)]
    cases hw : segsOptWidth base with
    | none => rfl
    | some w =>
      dsimp only; rw [Nat.add_comm n 1, geomSumSpec_add, optScalePos_add]; congr 1
      · simp [geomSumSpec, DyadPos.scale_zero, optAddPos, optScalePos]
      · cases geomSumSpec w a n with
        | none => rfl
        | some d =>
          simp only [optScalePos]; congr 1; rw [DyadPos.scale_add_exp]; congr 1
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

theorem segsOptHeight_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    segsOptHeight (expandAffineRepeatAux base a b j n) =
    match segsOptHeight base with
    | none => none
    | some h => optScalePos ((j : Int) * (a + b)) (geomSumSpec h (a + b) n) := by
  induction n generalizing j with
  | zero => cases segsOptHeight base <;> rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [segsOptHeight_append, segsOptHeight_shiftSegs, ih (j + 1)]
    cases hh : segsOptHeight base with
    | none => rfl
    | some h =>
      dsimp only; rw [Nat.add_comm n 1, geomSumSpec_add, optScalePos_add]; congr 1
      · simp only [geomSumSpec, optAddPos, optScalePos, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero]
        congr 2; rw [Int.mul_add]
      · cases geomSumSpec h (a + b) n with
        | none => rfl
        | some d =>
          simp only [optScalePos]; congr 1; rw [DyadPos.scale_add_exp]; congr 1
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

theorem expandGeomRunAux_eq_affineRepeat (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    expandGeomRunAux dx0 a s0 b j n = expandAffineRepeatAux [⟨dx0, s0⟩] a b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux expandAffineRepeatAux shiftSegs
    simp only [List.map_cons, List.map_nil, List.singleton_append, ih (j + 1)]

theorem expandAffineRepeatAux_split (base : List Seg) (a b : Int) (j m k : Nat) :
    expandAffineRepeatAux base a b j (m + k) =
    expandAffineRepeatAux base a b j m ++ expandAffineRepeatAux base a b (j + m) k := by
  induction m generalizing j with
  | zero => simp [expandAffineRepeatAux]
  | succ m ih =>
    have hmk : m + 1 + k = (m + k) + 1 := by omega
    rw [hmk]
    change shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) (m + k) =
           (shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffineRepeatAux base a b (j + 1) m) ++
           expandAffineRepeatAux base a b (j + (m + 1)) k
    rw [ih (j + 1), List.append_assoc]; rw [show j + 1 + m = j + (m + 1) by omega]

theorem shiftSegs_expandAffineRepeatAux (da db : Int) (base : List Seg) (a b : Int) (j n : Nat) :
    shiftSegs da db (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux (shiftSegs da db base) a b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [shiftSegs_append, ih (j + 1)]; congr 1
    rw [shiftSegs_comp, shiftSegs_comp, Int.add_comm da, Int.add_comm db]

theorem shiftSegs_expandAffineRepeatAux_offset (base : List Seg) (a b : Int) (m j n : Nat) :
    shiftSegs ((m : Int) * a) ((m : Int) * b) (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux base a b (m + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux; rw [shiftSegs_append, ih (j + 1)]
    rw [show m + (j + 1) = (m + j) + 1 by omega]; congr 1
    rw [shiftSegs_comp]; congr 1 <;> rw [Int.natCast_add, Int.add_mul]

theorem expandGeomRunAux_offset (dx0 : DyadPos) (a s0 b : Int) (m j n : Nat) :
    expandGeomRunAux (dx0.scale ((m : Int) * a)) a (s0 + (m : Int) * b) b j n =
    expandGeomRunAux dx0 a s0 b (m + j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandGeomRunAux; rw [ih (j + 1), DyadPos.scale_add_exp]
    rw [show m + (j + 1) = (m + j) + 1 by omega]; congr 1; congr 1
    · congr 1; rw [Int.natCast_add, Int.add_mul]
    · rw [Int.natCast_add, Int.add_mul]; omega

def buildPow2Table (w h : DyadPos) (a b : Int) : Nat → List (Nat × DyadPos × DyadPos)
  | 0 => []
  | j + 1 => (2 ^ j, pow2GeomSum w a j, pow2GeomSum h (a + b) j) :: buildPow2Table w h a b j

def liftCopyAux (a b : Int) (reps : Nat) :
    List (Nat × DyadPos × DyadPos) → Nat → DyadPos → Option DyadPos → Nat × DyadPos × Option DyadPos
  | [], kAcc, xRem, yAcc => (kAcc, xRem, yAcc)
  | (p2, bw, bh) :: rest, kAcc, xRem, yAcc =>
    if kAcc + p2 < reps then
      let wBlock := bw.scale ((kAcc : Int) * a)
      match xRem.cmp wBlock with
      | .gt =>
        let hBlock := bh.scale ((kAcc : Int) * (a + b))
        liftCopyAux a b reps rest (kAcc + p2) (xRem.sub wBlock) (optAddPos yAcc (some hBlock))
      | _ => liftCopyAux a b reps rest kAcc xRem yAcc
    else liftCopyAux a b reps rest kAcc xRem yAcc

def findGeomCopy (w h : DyadPos) (a b : Int) (reps : Nat) (x : DyadPos) (yAcc : Option DyadPos) :
    Nat × DyadPos × Option DyadPos :=
  liftCopyAux a b reps (buildPow2Table w h a b (log2Nat reps + 1)) 0 x yAcc

theorem liftCopyAux_sound (w h : DyadPos) (a b : Int) (reps : Nat) :
    ∀ (j kAcc : Nat) (xRem : DyadPos) (yAcc : Option DyadPos),
      kAcc < reps →
      (∀ d, geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ j)) = some d → xRem.cmp d ≠ .gt) →
      let res := liftCopyAux a b reps (buildPow2Table w h a b j) kAcc xRem yAcc
      res.1 < reps ∧
      res.2.1.cmp (w.scale ((res.1 : Int) * a)) ≠ .gt ∧
      (∀ (base : List Seg), segsOptWidth base = some w → segsOptHeight base = some h →
        evalPtAux (expandAffineRepeatAux base a b kAcc (reps - kAcc)) xRem yAcc =
        evalPtAux (shiftSegs ((res.1 : Int) * a) ((res.1 : Int) * b) base) res.2.1 res.2.2) := by
  intro j; induction j with
  | zero =>
    intro kAcc xRem yAcc hlt hbound
    simp only [buildPow2Table, liftCopyAux]
    have hmin : min (reps - kAcc) (2 ^ 0) = 1 := by simp; omega
    have hspec1 : geomSumSpec (w.scale ((kAcc : Int) * a)) a 1 = some (w.scale ((kAcc : Int) * a)) := by
      simp [geomSumSpec, DyadPos.scale_zero, optAddPos]
    have hle : xRem.cmp (w.scale ((kAcc : Int) * a)) ≠ .gt := hbound _ (by rw [hmin, hspec1])
    refine ⟨hlt, hle, fun base hw _ => ?_⟩
    rw [show reps - kAcc = 1 + (reps - kAcc - 1) by omega, expandAffineRepeatAux_split]
    have h1 : expandAffineRepeatAux base a b kAcc 1 = shiftSegs ((kAcc : Int) * a) ((kAcc : Int) * b) base := by
      simp [expandAffineRepeatAux]
    rw [h1]
    have hsp := evalPtAux_append_split (shiftSegs ((kAcc : Int) * a) ((kAcc : Int) * b) base)
      (expandAffineRepeatAux base a b (kAcc + 1) (reps - kAcc - 1)) xRem yAcc
    rw [segsOptWidth_shiftSegs, hw] at hsp; simp only [optScalePos] at hsp
    cases hc : xRem.cmp (w.scale ((kAcc : Int) * a)) with
    | gt => exact absurd hc hle
    | lt | eq => exact hsp
  | succ j ih =>
    intro kAcc xRem yAcc hlt hbound
    simp only [buildPow2Table, liftCopyAux]
    by_cases hfit : kAcc + 2 ^ j < reps
    · simp only [hfit, ↓reduceIte]
      have hbw_spec : some ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) =
                      geomSumSpec (w.scale ((kAcc : Int) * a)) a (2 ^ j) := by
        rw [geomSumSpec_scale, ← pow2GeomSum_eq_spec w a j]; rfl
      cases hcmp : xRem.cmp ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) with
      | lt | eq =>
        have hle_j : ∀ d, geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ j)) = some d →
            xRem.cmp d ≠ .gt := by
          intro d hd
          have hmin : min (reps - kAcc) (2 ^ j) = 2 ^ j := by omega
          rw [hmin, ← hbw_spec] at hd; injection hd with hd'; subst hd'
          rw [hcmp]; intro hc; cases hc
        exact ih kAcc xRem yAcc hlt hle_j
      | gt =>
        dsimp only
        have hle_next : ∀ d, geomSumSpec (w.scale (((kAcc + 2 ^ j : Nat) : Int) * a)) a (min (reps - (kAcc + 2 ^ j)) (2 ^ j)) = some d →
            (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a))).cmp d ≠ .gt := by
          intro d hd; rw [DyadPos.cmp_sub_iff hcmp]
          have hmin_sum : min (reps - kAcc) (2 ^ (j + 1)) = 2 ^ j + min (reps - (kAcc + 2 ^ j)) (2 ^ j) := by
            rw [Nat.pow_succ]; omega
          have htot : geomSumSpec (w.scale ((kAcc : Int) * a)) a (min (reps - kAcc) (2 ^ (j + 1))) =
                      some (((pow2GeomSum w a j).scale ((kAcc : Int) * a)).add d) := by
            rw [hmin_sum, geomSumSpec_add, ← hbw_spec, ← geomSumSpec_scale, DyadPos.scale_add_exp]
            rw [show (kAcc : Int) * a + ((2 ^ j : Nat) : Int) * a = ((kAcc + 2 ^ j : Nat) : Int) * a by
                  rw [Int.natCast_add, Int.add_mul], hd]; rfl
          exact hbound _ htot
        have hrec := ih (kAcc + 2 ^ j) (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a)))
          (optAddPos yAcc (some ((pow2GeomSum h (a + b) j).scale ((kAcc : Int) * (a + b))))) hfit hle_next
        refine ⟨hrec.1, hrec.2.1, fun base hw hh => ?_⟩
        rw [show reps - kAcc = 2 ^ j + (reps - (kAcc + 2 ^ j)) by omega, expandAffineRepeatAux_split]
        have hsp := evalPtAux_append_split (expandAffineRepeatAux base a b kAcc (2 ^ j))
          (expandAffineRepeatAux base a b (kAcc + 2 ^ j) (reps - (kAcc + 2 ^ j))) xRem yAcc
        simp only [segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux, hw, hh,
                   ← pow2GeomSum_eq_spec w a j, ← pow2GeomSum_eq_spec h (a + b) j, optScalePos, hcmp] at hsp
        rw [hsp]; exact hrec.2.2 base hw hh
    · simp only [hfit, ↓reduceIte]
      have hmin_eq : min (reps - kAcc) (2 ^ j) = min (reps - kAcc) (2 ^ (j + 1)) := by rw [Nat.pow_succ]; omega
      exact ih kAcc xRem yAcc hlt (fun d hd => hbound d (by rwa [← hmin_eq]))

theorem liftCopyAux_geomSum_eq (w h : DyadPos) (a b : Int) (reps : Nat) :
    ∀ (j kAcc : Nat) (xRem : DyadPos) (yAcc : Option DyadPos),
      let res := liftCopyAux a b reps (buildPow2Table w h a b j) kAcc xRem yAcc
      optAddPos (geomSumSpec w a res.1) (some res.2.1) = optAddPos (geomSumSpec w a kAcc) (some xRem) := by
  intro j; induction j with
  | zero => intro _ _ _; rfl
  | succ j ih =>
    intro kAcc xRem yAcc; simp only [buildPow2Table, liftCopyAux]
    by_cases hfit : kAcc + 2 ^ j < reps
    · simp only [hfit, ↓reduceIte]
      cases hcmp : xRem.cmp ((pow2GeomSum w a j).scale ((kAcc : Int) * a)) with
      | lt | eq => exact ih kAcc xRem yAcc
      | gt =>
        dsimp only
        rw [ih (kAcc + 2 ^ j) (xRem.sub ((pow2GeomSum w a j).scale ((kAcc : Int) * a))) _]
        rw [geomSumSpec_add, ← pow2GeomSum_eq_spec w a j]
        simp only [optScalePos, optAddPos_assoc]; congr 1; simp only [optAddPos]
        rw [DyadPos.add_comm, DyadPos.sub_add_cancel hcmp]
    · simp only [hfit, ↓reduceIte]; exact ih kAcc xRem yAcc

-- =============================================================================
-- Exact Hierarchical `SegSLP` (with `.single`, `.geomRun`, `.shift`, `.repeat`, `.affineRepeat`, `.cat`)
-- =============================================================================

inductive SegRule where
  | empty
  | single       (s : Seg)
  | geomRun      (dx0 : DyadPos) (a : Int) (s0 : Int) (b : Int) (len : Nat)
  | shift        (child : Nat) (da : Int) (db : Int)
  | repeat       (child : Nat) (reps : Nat)
  | affineRepeat (child : Nat) (a : Int) (b : Int) (reps : Nat)
  | cat          (left right : Nat)
  deriving DecidableEq, Repr

def SegRule.wf (bound : Nat) : SegRule → Prop
  | .empty | .single _ | .geomRun _ _ _ _ _ => True
  | .shift c _ _ | .repeat c _ | .affineRepeat c _ _ _ => c < bound
  | .cat l r => l < bound ∧ r < bound

def SegRule.repsOf : SegRule → Nat
  | .geomRun _ _ _ _ len => len
  | .repeat _ reps => reps
  | .affineRepeat _ _ _ reps => reps
  | _ => 1

def SegRulesWF (rules : List SegRule) : Prop :=
  ∀ i (hi : i < rules.length), (rules[i]'hi).wf i

structure SegSLP where
  rules : List SegRule
  wf    : SegRulesWF rules
  root  : Nat
  hroot : root < rules.length

def SegSLP.size (G : SegSLP) : Nat := G.rules.length
def SegSLP.maxReps (G : SegSLP) : Nat := G.rules.foldl (fun acc r => max acc r.repsOf) 1

theorem SegSLP.size_pos (G : SegSLP) : 1 ≤ G.size := by
  have := G.hroot; unfold SegSLP.size; omega

theorem foldl_max_ge (l : List SegRule) (init : Nat) :
    init ≤ l.foldl (fun acc r => max acc r.repsOf) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init r.repsOf))

theorem foldl_max_mem (l : List SegRule) (init : Nat) :
    ∀ r ∈ l, r.repsOf ≤ l.foldl (fun acc x => max acc x.repsOf) init := by
  induction l generalizing init with
  | nil => intro _ hr; cases hr
  | cons x xs ih =>
    intro r hr; simp only [List.foldl_cons]
    cases hr with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge xs _)
    | tail _ hmem => exact ih (max init x.repsOf) r hmem

theorem foldl_max_append_one (l1 l2 : List SegRule) :
    (l1 ++ l2).foldl (fun acc r => max acc r.repsOf) 1 =
    max (l1.foldl (fun acc r => max acc r.repsOf) 1) (l2.foldl (fun acc r => max acc r.repsOf) 1) := by
  have hgen : ∀ (xs : List SegRule) (a b : Nat),
      xs.foldl (fun acc r => max acc r.repsOf) (max a b) =
      max a (xs.foldl (fun acc r => max acc r.repsOf) b) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih => intro a b; simp only [List.foldl_cons, Nat.max_assoc]; exact ih a (max b x.repsOf)
  rw [List.foldl_append]
  have hge := foldl_max_ge l1 1
  conv => lhs; rw [(Nat.max_eq_left hge).symm]
  exact hgen l2 _ 1

theorem foldl_max_append_bound (rules extra : List SegRule)
    (hbound : ∀ r ∈ extra, r.repsOf ≤ rules.foldl (fun acc r => max acc r.repsOf) 1) :
    (rules ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤
    rules.foldl (fun acc r => max acc r.repsOf) 1 := by
  rw [List.foldl_append]
  have hgen : ∀ (l : List SegRule) (acc : Nat), (∀ r ∈ l, r.repsOf ≤ acc) →
      l.foldl (fun a r => max a r.repsOf) acc = acc := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hb; simp only [List.foldl_cons]
      rw [Nat.max_eq_left (hb x (List.Mem.head _))]
      exact ih acc (fun r hr => hb r (List.Mem.tail _ hr))
  rw [hgen extra _ hbound]; exact Nat.le_refl _

theorem segRulesWF_append_extra {rules extra : List SegRule}
    (hwf : SegRulesWF rules)
    (hex : ∀ j (hj : j < extra.length), (extra[j]'hj).wf (rules.length + j)) :
    SegRulesWF (rules ++ extra) := by
  intro i hi
  by_cases hlt : i < rules.length
  · rw [List.getElem_append_left hlt]; exact hwf i hlt
  · rw [List.getElem_append_right (by omega)]
    have hj : i - rules.length < extra.length := by simp at hi; omega
    have h := hex (i - rules.length) hj
    rwa [show rules.length + (i - rules.length) = i by omega] at h

def expandRuleFuel (rules : List SegRule) : Nat → Nat → List Seg
  | 0, _ => []
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => []
    | some .empty => []
    | some (.single s) => [s]
    | some (.geomRun dx0 a s0 b len) => expandGeomRunAux dx0 a s0 b 0 len
    | some (.shift c da db) => shiftSegs da db (expandRuleFuel rules fuel c)
    | some (.repeat c reps) => expandAffineRepeatAux (expandRuleFuel rules fuel c) 0 0 0 reps
    | some (.affineRepeat c a b reps) => expandAffineRepeatAux (expandRuleFuel rules fuel c) a b 0 reps
    | some (.cat l r) => expandRuleFuel rules fuel l ++ expandRuleFuel rules fuel r

def expandRule (rules : List SegRule) (idx : Nat) : List Seg :=
  expandRuleFuel rules (idx + 1) idx

theorem expandRuleFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      expandRuleFuel rules f1 idx = expandRuleFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold expandRuleFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]
        have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c da db =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (shiftSegs da db) (ih f2 c (by omega) (by omega))
        | «repeat» c reps =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps) (ih f2 c (by omega) (by omega))
        | affineRepeat c a b reps =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem expandRule_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    expandRule rules idx =
    match rules[idx]'hi with
    | .empty => []
    | .single s => [s]
    | .geomRun dx0 a s0 b len => expandGeomRunAux dx0 a s0 b 0 len
    | .shift c da db => shiftSegs da db (expandRule rules c)
    | .repeat c reps => expandAffineRepeatAux (expandRule rules c) 0 0 0 reps
    | .affineRepeat c a b reps => expandAffineRepeatAux (expandRule rules c) a b 0 reps
    | .cat l r => expandRule rules l ++ expandRule rules r := by
  conv => lhs; unfold expandRule expandRuleFuel
  rw [List.getElem?_eq_getElem hi]
  have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c da db =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    exact congrArg (shiftSegs da db) (expandRuleFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | «repeat» c reps =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps)
      (expandRuleFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | affineRepeat c a b reps =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps)
      (expandRuleFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
    rw [expandRuleFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        expandRuleFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem expandRule_eq_of_getElem? {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} {r : SegRule}
    (h : rules[idx]? = some r) :
    expandRule rules idx =
    match r with
    | .empty => []
    | .single s => [s]
    | .geomRun dx0 a s0 b len => expandGeomRunAux dx0 a s0 b 0 len
    | .shift c da db => shiftSegs da db (expandRule rules c)
    | .repeat c reps => expandAffineRepeatAux (expandRule rules c) 0 0 0 reps
    | .affineRepeat c a b reps => expandAffineRepeatAux (expandRule rules c) a b 0 reps
    | .cat l r' => expandRule rules l ++ expandRule rules r' := by
  have hi : idx < rules.length := by
    by_cases hc : idx < rules.length; exact hc
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [expandRule_eq_of_wf hwf hi]
  rw [List.getElem?_eq_getElem hi] at h; injection h with hr; rw [hr]; cases r <;> rfl

theorem expandRule_append_prefix {rules : List SegRule} (hwf : SegRulesWF rules) (extra : List SegRule) :
    ∀ idx < rules.length, expandRule (rules ++ extra) idx = expandRule rules idx := by
  intro idx hi
  have hfuel : ∀ f idx', idx' < rules.length → idx' < f →
      expandRuleFuel (rules ++ extra) f idx' = expandRuleFuel rules f idx' := by
    intro f; induction f with
    | zero => intro _ _ h; omega
    | succ f ihf =>
      intro idx' hi' hf'; unfold expandRuleFuel
      rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi']
      have hrwf := hwf idx' hi'
      cases hr : rules[idx']'hi' with
      | empty | single _ | geomRun _ _ _ _ _ => rfl
      | shift c da db =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (shiftSegs da db) (ihf c (by omega) (by omega))
      | «repeat» c reps =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps) (ihf c (by omega) (by omega))
      | affineRepeat c a b reps =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ihf c (by omega) (by omega))
      | cat l r =>
        rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
        rw [ihf l (by omega) (by omega), ihf r (by omega) (by omega)]
  exact hfuel (idx + 1) idx hi (by omega)

def SegSLP.expand (G : SegSLP) : List Seg := expandRule G.rules G.root
def SegSLP.toPA (G : SegSLP) : PAHomeo := ⟨simplifySegs G.expand, simplifySegs_canonical _⟩

-- Rule index shifting for combining two `SegSLP` DAGs:
def SegRule.shiftIdx (off : Nat) : SegRule → SegRule
  | .empty => .empty
  | .single s => .single s
  | .geomRun dx0 a s0 b len => .geomRun dx0 a s0 b len
  | .shift c da db => .shift (c + off) da db
  | .repeat c reps => .repeat (c + off) reps
  | .affineRepeat c a b reps => .affineRepeat (c + off) a b reps
  | .cat l r => .cat (l + off) (r + off)

theorem SegRule.shiftIdx_repsOf (off : Nat) (r : SegRule) : (r.shiftIdx off).repsOf = r.repsOf := by
  cases r <;> rfl

theorem SegRule.shiftIdx_wf {off bound : Nat} {r : SegRule} (h : r.wf bound) :
    (r.shiftIdx off).wf (bound + off) := by
  cases r with
  | empty | single _ | geomRun _ _ _ _ _ => trivial
  | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; omega
  | cat _ _ => simp only [SegRule.wf] at h; simp only [SegRule.shiftIdx, SegRule.wf]; exact ⟨by omega, by omega⟩

theorem segRulesWF_append_shifted {r1 r2 : List SegRule} (h1 : SegRulesWF r1) (h2 : SegRulesWF r2) :
    SegRulesWF (r1 ++ r2.map (SegRule.shiftIdx r1.length)) := by
  intro i hi
  by_cases hlt : i < r1.length
  · rw [List.getElem_append_left hlt]; exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have hj : i - r1.length < r2.length := by simp at hi; omega
    rw [List.getElem_map]
    have hwf := SegRule.shiftIdx_wf (off := r1.length) (h2 (i - r1.length) hj)
    rwa [show i - r1.length + r1.length = i by omega] at hwf

theorem expandRule_append_shifted_right {r1 r2 : List SegRule} (h1 : SegRulesWF r1) (h2 : SegRulesWF r2) :
    ∀ j < r2.length,
      expandRule (r1 ++ r2.map (SegRule.shiftIdx r1.length)) (r1.length + j) = expandRule r2 j := by
  let comb := r1 ++ r2.map (SegRule.shiftIdx r1.length)
  have hwf : SegRulesWF comb := segRulesWF_append_shifted h1 h2
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hlt_c : r1.length + j < comb.length := by simp [comb]; omega
    have hget : comb[r1.length + j]'hlt_c = (r2[j]'hj).shiftIdx r1.length := by
      simp only [comb]; rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, List.getElem_map]
    rw [expandRule_eq_of_wf hwf hlt_c, hget, expandRule_eq_of_wf h2 hj]
    have hwf_j := h2 j hj
    cases hr : r2[j]'hj with
    | empty | single _ | geomRun _ _ _ _ _ => rfl
    | shift c da db =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (shiftSegs da db) (ih c hwf_j (by omega))
    | «repeat» c reps =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (fun base => expandAffineRepeatAux base 0 0 0 reps) (ih c hwf_j (by omega))
    | affineRepeat c a b reps =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm c r1.length]
      exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps) (ih c hwf_j (by omega))
    | cat l r =>
      rw [hr] at hwf_j; simp only [SegRule.wf] at hwf_j
      simp only [SegRule.shiftIdx, Nat.add_comm l r1.length, Nat.add_comm r r1.length]
      rw [ih l hwf_j.1 (by omega), ih r hwf_j.2 (by omega)]

theorem foldl_max_map_shiftIdx (l : List SegRule) (off init : Nat) :
    (l.map (SegRule.shiftIdx off)).foldl (fun acc r => max acc r.repsOf) init =
    l.foldl (fun acc r => max acc r.repsOf) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, SegRule.shiftIdx_repsOf]; exact ih _

-- =============================================================================
-- Exact Bottom-Up Spans, DAG Depth, & Verified `DetPolyRAM` Point Evaluator `evalSegSLP`
-- =============================================================================

abbrev SegSpan := Option DyadPos × Option DyadPos

def computeRuleSpan (spans : List SegSpan) : SegRule → SegSpan
  | .empty => (none, none)
  | .single s => (some s.dx, some (s.dx.scale s.logSlope))
  | .geomRun dx0 a s0 b len => (dyadGeomSum dx0 a len, dyadGeomSum (dx0.scale s0) (a + b) len)
  | .shift c da db =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) => (optScalePos da w, optScalePos (da + db) h)
  | .repeat c reps =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) =>
      (match w with | none => none | some dw => dyadGeomSum dw 0 reps,
       match h with | none => none | some dh => dyadGeomSum dh 0 reps)
  | .affineRepeat c a b reps =>
    match spans[c]? with
    | none => (none, none)
    | some (w, h) =>
      (match w with | none => none | some dw => dyadGeomSum dw a reps,
       match h with | none => none | some dh => dyadGeomSum dh (a + b) reps)
  | .cat l r =>
    match spans[l]?, spans[r]? with
    | some (wl, hl), some (wr, hr) => (optAddPos wl wr, optAddPos hl hr)
    | _, _ => (none, none)

def buildSpansAux : List SegRule → List SegSpan → List SegSpan
  | [], acc => acc
  | r :: rs, acc => buildSpansAux rs (acc ++ [computeRuleSpan acc r])

def buildSpans (rules : List SegRule) : List SegSpan := buildSpansAux rules []

theorem buildSpansAux_length (rs : List SegRule) (acc : List SegSpan) :
    (buildSpansAux rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [buildSpansAux]
  | cons r rs ih => simp [buildSpansAux, ih]; omega

theorem buildSpans_sound (rules : List SegRule) (hwf : SegRulesWF rules) :
    (buildSpans rules).length = rules.length ∧
    ∀ i < rules.length,
      (buildSpans rules)[i]? = some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i)) := by
  have hgen : ∀ (rs pref : List SegRule) (acc : List SegSpan),
      pref ++ rs = rules → acc.length = pref.length →
      (∀ i < pref.length, acc[i]? = some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i))) →
      ∀ i < rules.length, (buildSpansAux rs acc)[i]? =
        some (segsOptWidth (expandRule rules i), segsOptHeight (expandRule rules i)) := by
    intro rs; induction rs with
    | nil =>
      intro pref acc heq _ hacc i hi; simp only [List.append_nil] at heq; subst heq; exact hacc i hi
    | cons r rs ih =>
      intro pref acc heq hlen hacc
      have hidx_lt : pref.length < rules.length := by rw [← heq]; simp
      have hget_r : rules[pref.length]'hidx_lt = r := by
        have : (pref ++ r :: rs)[pref.length]'(by simp) = r := by simp
        simpa [heq] using this
      have hwf_r : r.wf pref.length := by rw [← hget_r]; exact hwf pref.length hidx_lt
      have hspan_r : computeRuleSpan acc r =
          (segsOptWidth (expandRule rules pref.length), segsOptHeight (expandRule rules pref.length)) := by
        rw [expandRule_eq_of_wf hwf hidx_lt, hget_r]
        cases r with
        | empty => rfl
        | single _ => rfl
        | geomRun dx0 a s0 b len =>
          dsimp only
          rw [expandGeomRunAux_eq_affineRepeat, segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux]
          simp only [computeRuleSpan, segsOptWidth, segsOptHeight, optAddPos, dyadGeomSum_eq_spec, Int.natCast_zero, Int.zero_mul]
          apply Prod.ext <;> dsimp only
          · cases geomSumSpec dx0 a len with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
          · cases geomSumSpec (dx0.scale s0) (a + b) len with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
        | shift c da db =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc c hwf_r, segsOptWidth_shiftSegs, segsOptHeight_shiftSegs]
        | «repeat» c reps =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc c hwf_r, segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux,
                     Int.natCast_zero, Int.zero_mul, Int.add_zero]
          apply Prod.ext <;> dsimp only
          · cases segsOptWidth (expandRule rules c) with
            | none => rfl
            | some w =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec w 0 reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
          · cases segsOptHeight (expandRule rules c) with
            | none => rfl
            | some h =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec h 0 reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
        | affineRepeat c a b reps =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc c hwf_r, segsOptWidth_expandAffineRepeatAux, segsOptHeight_expandAffineRepeatAux,
                     Int.natCast_zero, Int.zero_mul]
          apply Prod.ext <;> dsimp only
          · cases segsOptWidth (expandRule rules c) with
            | none => rfl
            | some w =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec w a reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
          · cases segsOptHeight (expandRule rules c) with
            | none => rfl
            | some h =>
              dsimp only; rw [dyadGeomSum_eq_spec]
              cases geomSumSpec h (a + b) reps with | none => rfl | some d => simp [optScalePos, DyadPos.scale_zero]
        | cat l r' =>
          dsimp only; simp only [SegRule.wf] at hwf_r
          simp only [computeRuleSpan, hacc l hwf_r.1, hacc r' hwf_r.2, segsOptWidth_append, segsOptHeight_append]
      unfold buildSpansAux
      apply ih (pref ++ [r]) (acc ++ [computeRuleSpan acc r]) (by simp [List.append_assoc, heq]) (by simp [hlen])
      intro i hi
      by_cases hlt : i < pref.length
      · rw [List.getElem?_append_left (by omega)]; exact hacc i hlt
      · have heqi : i = pref.length := by simp at hi; omega
        subst heqi; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; simp [hspan_r]
  refine ⟨by unfold buildSpans; rw [buildSpansAux_length]; simp, fun i hi => ?_⟩
  exact hgen rules [] [] rfl rfl (fun _ h => by simp at h) i hi

def evalRuleDown (rules : List SegRule) (spans : List SegSpan) :
    Nat → Nat → Int → Int → DyadPos → Option DyadPos → DyadPos
  | 0, _, _, _, xRem, yAcc => optAddRight yAcc xRem
  | fuel + 1, idx, da, db, xRem, yAcc =>
    match rules[idx]? with
    | none => optAddRight yAcc xRem
    | some .empty => optAddRight yAcc xRem
    | some (.single s) => optAddRight yAcc (xRem.scale (s.logSlope + db))
    | some (.geomRun dx0 a s0 b len) =>
      if len = 0 then optAddRight yAcc xRem
      else
        let (k, xIn, yIn) := findGeomCopy (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b len xRem yAcc
        optAddRight yIn (xIn.scale (s0 + db + (k : Int) * b))
    | some (.shift c da' db') =>
      evalRuleDown rules spans fuel c (da + da') (db + db') xRem yAcc
    | some (.repeat c reps) =>
      match spans[c]? with
      | some (some wc, some hc) =>
        if reps = 0 then optAddRight yAcc xRem
        else
          let (_, xIn, yIn) := findGeomCopy (wc.scale da) (hc.scale (da + db)) 0 0 reps xRem yAcc
          evalRuleDown rules spans fuel c da db xIn yIn
      | _ => optAddRight yAcc xRem
    | some (.affineRepeat c a b reps) =>
      match spans[c]? with
      | some (some wc, some hc) =>
        if reps = 0 then optAddRight yAcc xRem
        else
          let (k, xIn, yIn) := findGeomCopy (wc.scale da) (hc.scale (da + db)) a b reps xRem yAcc
          evalRuleDown rules spans fuel c (da + (k : Int) * a) (db + (k : Int) * b) xIn yIn
      | _ => optAddRight yAcc xRem
    | some (.cat l r) =>
      match spans[l]? with
      | some (none, _) => evalRuleDown rules spans fuel r da db xRem yAcc
      | some (some wl, hl) =>
        let wl' := wl.scale da
        match xRem.cmp wl' with
        | .gt => evalRuleDown rules spans fuel r da db (xRem.sub wl') (optAddPos yAcc (optScalePos (da + db) hl))
        | _   => evalRuleDown rules spans fuel l da db xRem yAcc
      | none => optAddRight yAcc xRem

def evalSegSLP (G : SegSLP) (x : DyadPos) : DyadPos :=
  let spans := buildSpans G.rules
  match spans[G.root]? with
  | some (some w, some h) =>
    match x.cmp w with
    | .gt => h.add (x.sub w)
    | _   => evalRuleDown G.rules spans (G.root + 1) G.root 0 0 x none
  | _ => x

theorem theorem_evalSegSLP_sound (G : SegSLP) (x : DyadPos) :
    evalSegSLP G x = G.toPA.evalPt x := by
  have hsp := buildSpans_sound G.rules G.wf
  have hdown : ∀ (fuel idx : Nat) (da db : Int) (xRem : DyadPos) (yAcc : Option DyadPos) (w : DyadPos),
      idx < G.rules.length → idx < fuel →
      segsOptWidth (expandRule G.rules idx) = some w →
      xRem.cmp (w.scale da) ≠ .gt →
      evalRuleDown G.rules (buildSpans G.rules) fuel idx da db xRem yAcc =
      evalPtAux (shiftSegs da db (expandRule G.rules idx)) xRem yAcc := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ _ _ h; omega
    | succ fuel ih =>
      intro idx da db xRem yAcc w hi hf hw hle
      unfold evalRuleDown; rw [List.getElem?_eq_getElem hi]
      have hrwf := G.wf idx hi
      have hexp := expandRule_eq_of_wf G.wf hi
      cases hr : G.rules[idx]'hi with
      | empty => rw [hr] at hexp; rw [hexp] at hw; simp [segsOptWidth] at hw
      | single s =>
        rw [hr] at hexp; rw [hexp] at hw ⊢
        simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
        unfold shiftSegs; simp only [List.map_cons, List.map_nil]; unfold evalPtAux
        cases hc : xRem.cmp (s.dx.scale da) with
        | gt => exact absurd hc hle
        | lt | eq => dsimp only; cases yAcc <;> rfl
      | geomRun dx0 a s0 b len =>
        rw [hr] at hexp; dsimp only at hexp ⊢; rw [hexp] at hw ⊢
        have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
        simp only [hlen_ne, ↓reduceIte]
        rw [expandGeomRunAux_eq_affineRepeat] at hw ⊢
        rw [shiftSegs_expandAffineRepeatAux]
        have hw_spec : some (w.scale da) = geomSumSpec (dx0.scale da) a len := by
          rw [segsOptWidth_expandAffineRepeatAux] at hw
          simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
          rw [geomSumSpec_scale]
          cases hg : geomSumSpec dx0 a len with
          | none => rw [hg] at hw; cases hw
          | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
        have hfind := liftCopyAux_sound (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b len
          (log2Nat len + 1) 0 xRem yAcc (by omega)
          (fun d hd => by
            have hmin : min (len - 0) (2 ^ (log2Nat len + 1)) = len := by have := pow2_log2Nat_succ_gt len; omega
            rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
            injection hd with hd'; subst hd'; exact hle)
        unfold findGeomCopy; dsimp only at hfind ⊢
        generalize hres : liftCopyAux a b len (buildPow2Table (dx0.scale da) ((dx0.scale s0).scale (da + db)) a b (log2Nat len + 1)) 0 xRem yAcc = res at hfind ⊢
        rcases res with ⟨k, xIn, yIn⟩
        have hw1 : segsOptWidth (shiftSegs da db [⟨dx0, s0⟩]) = some (dx0.scale da) := rfl
        have hh1 : segsOptHeight (shiftSegs da db [⟨dx0, s0⟩]) = some ((dx0.scale s0).scale (da + db)) := by
          simp only [shiftSegs, List.map_cons, List.map_nil, segsOptHeight, optAddPos, DyadPos.scale_add_exp]
          congr 1; congr 1; omega
        have hev := hfind.2.2 _ hw1 hh1
        simp only [Nat.sub_zero] at hev; rw [hev]
        simp only [shiftSegs, List.map_cons, List.map_nil, evalPtAux]
        cases hc : xIn.cmp ((dx0.scale da).scale ((k : Int) * a)) with
        | gt => exact absurd hc hfind.2.1
        | lt | eq => dsimp only; cases yIn <;> rfl
      | shift c da' db' =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [segsOptWidth_shiftSegs] at hw
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [hwc] at hw; cases hw
        | some wc =>
          rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
          rw [DyadPos.scale_add_exp] at hle
          have hle' : xRem.cmp (wc.scale (da + da')) ≠ .gt := by rwa [show da + da' = da' + da by omega]
          rw [ih c (da + da') (db + db') xRem yAcc wc (by omega) (by omega) hwc hle', shiftSegs_comp]
      | «repeat» c reps =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [hsp.2 c (by omega)]
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
        | some wc =>
          have hne_c : expandRule G.rules c ≠ [] := fun h => by rw [h] at hwc; cases hwc
          cases hhc : segsOptHeight (expandRule G.rules c) with
          | none => exact absurd ((segsOptHeight_none_iff _).mp hhc) hne_c
          | some hc =>
            dsimp only
            have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
            simp only [hreps_ne, ↓reduceIte]; rw [shiftSegs_expandAffineRepeatAux]
            have hw_spec : some (w.scale da) = geomSumSpec (wc.scale da) 0 reps := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc 0 reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hfind := liftCopyAux_sound (wc.scale da) (hc.scale (da + db)) 0 0 reps
              (log2Nat reps + 1) 0 xRem yAcc (by omega)
              (fun d hd => by
                have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
                rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
                injection hd with hd'; subst hd'; exact hle)
            unfold findGeomCopy; dsimp only at hfind ⊢
            generalize hres : liftCopyAux 0 0 reps (buildPow2Table (wc.scale da) (hc.scale (da + db)) 0 0 (log2Nat reps + 1)) 0 xRem yAcc = res at hfind ⊢
            rcases res with ⟨k, xIn, yIn⟩
            have hev := hfind.2.2 (shiftSegs da db (expandRule G.rules c))
              (by rw [segsOptWidth_shiftSegs, hwc]; rfl) (by rw [segsOptHeight_shiftSegs, hhc]; rfl)
            simp only [Nat.sub_zero, Int.mul_zero, shiftSegs_zero] at hev
            rw [hev]
            have hle_c : xIn.cmp (wc.scale da) ≠ .gt := by
              have h0 := hfind.2.1; simp only [Int.mul_zero, DyadPos.scale_zero] at h0; exact h0
            exact ih c da db xIn yIn wc (by omega) (by omega) hwc hle_c
      | affineRepeat c a b reps =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [hsp.2 c (by omega)]
        cases hwc : segsOptWidth (expandRule G.rules c) with
        | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
        | some wc =>
          have hne_c : expandRule G.rules c ≠ [] := fun h => by rw [h] at hwc; cases hwc
          cases hhc : segsOptHeight (expandRule G.rules c) with
          | none => exact absurd ((segsOptHeight_none_iff _).mp hhc) hne_c
          | some hc =>
            dsimp only
            have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
            simp only [hreps_ne, ↓reduceIte]; rw [shiftSegs_expandAffineRepeatAux]
            have hw_spec : some (w.scale da) = geomSumSpec (wc.scale da) a reps := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hfind := liftCopyAux_sound (wc.scale da) (hc.scale (da + db)) a b reps
              (log2Nat reps + 1) 0 xRem yAcc (by omega)
              (fun d hd => by
                have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
                rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, ← hw_spec] at hd
                injection hd with hd'; subst hd'; exact hle)
            unfold findGeomCopy; dsimp only at hfind ⊢
            generalize hres : liftCopyAux a b reps (buildPow2Table (wc.scale da) (hc.scale (da + db)) a b (log2Nat reps + 1)) 0 xRem yAcc = res at hfind ⊢
            rcases res with ⟨k, xIn, yIn⟩
            have hev := hfind.2.2 (shiftSegs da db (expandRule G.rules c))
              (by rw [segsOptWidth_shiftSegs, hwc]; rfl) (by rw [segsOptHeight_shiftSegs, hhc]; rfl)
            simp only [Nat.sub_zero] at hev; rw [hev]
            have hle_c : xIn.cmp (wc.scale (da + (k : Int) * a)) ≠ .gt := by rw [← DyadPos.scale_add_exp]; exact hfind.2.1
            rw [ih c (da + (k : Int) * a) (db + (k : Int) * b) xIn yIn wc (by omega) (by omega) hwc hle_c,
                shiftSegs_comp, Int.add_comm ((k : Int) * a) da, Int.add_comm ((k : Int) * b) db]
      | cat l r =>
        rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; rw [hexp] at hw ⊢
        simp only [SegRule.wf] at hrwf; rw [hsp.2 l (by omega), shiftSegs_append]
        have hsplit := evalPtAux_append_split (shiftSegs da db (expandRule G.rules l))
          (shiftSegs da db (expandRule G.rules r)) xRem yAcc
        rw [segsOptWidth_shiftSegs, segsOptHeight_shiftSegs] at hsplit
        cases hwl : segsOptWidth (expandRule G.rules l) with
        | none =>
          rw [hwl] at hsplit; simp only [optScalePos] at hsplit; rw [hsplit]
          rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
          exact ih r da db xRem yAcc w (by omega) (by omega) hw hle
        | some wl =>
          rw [hwl] at hsplit; simp only [optScalePos] at hsplit; dsimp only at hsplit ⊢
          cases hcmp : xRem.cmp (wl.scale da) with
          | lt | eq =>
            rw [hcmp] at hsplit; rw [hsplit]
            exact ih l da db xRem yAcc wl (by omega) (by omega) hwl (by rw [hcmp]; intro hc; cases hc)
          | gt =>
            rw [hcmp] at hsplit; rw [hsplit]; rw [segsOptWidth_append, hwl] at hw
            cases hwr : segsOptWidth (expandRule G.rules r) with
            | none => exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw; exact hle hcmp
            | some wr =>
              rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
              have hle_r : (xRem.sub (wl.scale da)).cmp (wr.scale da) ≠ .gt := by
                rw [DyadPos.cmp_sub_iff hcmp, ← DyadPos.scale_add]; exact hle
              exact ih r da db (xRem.sub (wl.scale da))
                (optAddPos yAcc (optScalePos (da + db) (segsOptHeight (expandRule G.rules l)))) wr (by omega) (by omega) hwr hle_r
  unfold evalSegSLP PAHomeo.evalPt SegSLP.toPA SegSLP.expand; dsimp only
  rw [theorem_evalPtAux_simplifySegs, hsp.2 G.root G.hroot]
  cases hw : segsOptWidth (expandRule G.rules G.root) with
  | none => rw [(segsOptWidth_none_iff _).mp hw]; rfl
  | some w =>
    have hne : expandRule G.rules G.root ≠ [] := fun h => by rw [h] at hw; cases hw
    cases hh : segsOptHeight (expandRule G.rules G.root) with
    | none => exact absurd ((segsOptHeight_none_iff _).mp hh) hne
    | some h =>
      dsimp only
      cases hc : x.cmp w with
      | gt =>
        have hsp_nil := evalPtAux_append_split (expandRule G.rules G.root) [] x none
        rw [List.append_nil, hw, hh] at hsp_nil; dsimp only at hsp_nil; rw [hc] at hsp_nil; exact hsp_nil.symm
      | lt | eq =>
        have hle : x.cmp (w.scale 0) ≠ .gt := by rw [DyadPos.scale_zero, hc]; intro c; cases c
        have hd := hdown (G.root + 1) G.root 0 0 x none w G.hroot (by omega) hw hle
        rw [shiftSegs_zero] at hd; exact hd

def SegRule.stepCost : SegRule → Nat
  | .geomRun _ _ _ _ len => 2 * (log2Nat (len + 1) + 2)
  | .repeat _ reps => 2 * (log2Nat (reps + 1) + 2)
  | .affineRepeat _ _ _ reps => 2 * (log2Nat (reps + 1) + 2)
  | _ => 1

def SegSLP.spanBuildSteps (G : SegSLP) : Nat := G.rules.foldl (fun acc r => acc + r.stepCost) 0

def evalDownSteps (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => 1
    | some .empty | some (.single _) => 1
    | some (.geomRun _ _ _ _ len) => 2 * (log2Nat (len + 1) + 2)
    | some (.shift c _ _) => 1 + evalDownSteps rules fuel c
    | some (.repeat c reps) => 2 * (log2Nat (reps + 1) + 2) + evalDownSteps rules fuel c
    | some (.affineRepeat c _ _ reps) => 2 * (log2Nat (reps + 1) + 2) + evalDownSteps rules fuel c
    | some (.cat l r) => 1 + max (evalDownSteps rules fuel l) (evalDownSteps rules fuel r)

def SegSLP.totalEvalSteps (G : SegSLP) : Nat :=
  G.spanBuildSteps + evalDownSteps G.rules (G.root + 1) G.root + 1

theorem theorem_evalSegSLP_polyram_cost (G : SegSLP) :
    G.totalEvalSteps ≤ 4 * G.size * (log2Nat (G.maxReps + 1) + 2) + 1 := by
  let perNode := 2 * (log2Nat (G.maxReps + 1) + 2)
  have hrule_le : ∀ r ∈ G.rules, r.stepCost ≤ perNode := by
    intro r hr; have hrm : r.repsOf ≤ G.maxReps := foldl_max_mem G.rules 1 r hr
    cases r with
    | empty | single _ | shift _ _ _ | cat _ _ => simp [SegRule.stepCost, perNode]; omega
    | geomRun _ _ _ _ len =>
      have := log2Nat_mono (show len + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
    | «repeat» _ reps =>
      have := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
    | affineRepeat _ _ _ reps =>
      have := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by simp [SegRule.repsOf] at hrm; omega)
      simp [SegRule.stepCost, perNode]; omega
  have hspan : G.spanBuildSteps ≤ G.size * perNode := by
    have hgen : ∀ (l : List SegRule) (acc : Nat), (∀ r ∈ l, r.stepCost ≤ perNode) →
        l.foldl (fun a r => a + r.stepCost) acc ≤ acc + l.length * perNode := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro acc hall; simp only [List.foldl_cons, List.length_cons]
        have hx := hall x (List.Mem.head xs)
        have hrec := ih (acc + x.stepCost) (fun r hr => hall r (List.Mem.tail x hr))
        rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [SegSLP.spanBuildSteps, SegSLP.size] using hgen G.rules 0 hrule_le
  have hdown : ∀ (fuel idx : Nat), idx < G.rules.length → evalDownSteps G.rules fuel idx ≤ (idx + 1) * perNode := by
    intro fuel; induction fuel with
    | zero =>
      intro idx _; have : 1 ≤ perNode := by simp [perNode]; omega
      have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega)
      simp [evalDownSteps]; omega
    | succ fuel ih =>
      intro idx hi; unfold evalDownSteps; rw [List.getElem?_eq_getElem hi]
      have hwf := G.wf idx hi; have hrle := hrule_le _ (List.getElem_mem hi)
      cases hr : G.rules[idx]'hi with
      | empty | single _ =>
        dsimp only; have : 1 ≤ perNode := by simp [perNode]; omega
        have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega); omega
      | geomRun _ _ _ _ len =>
        dsimp only; rw [hr] at hrle; simp only [SegRule.stepCost] at hrle
        have : 1 * perNode ≤ (idx + 1) * perNode := Nat.mul_le_mul_right perNode (by omega); omega
      | shift c _ _ =>
        dsimp only; rw [hr] at hwf; simp only [SegRule.wf] at hwf
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; simp [perNode] at hrec hm ⊢; omega
      | «repeat» c reps =>
        dsimp only; rw [hr] at hwf hrle; simp only [SegRule.wf] at hwf; simp only [SegRule.stepCost] at hrle
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      | affineRepeat c _ _ reps =>
        dsimp only; rw [hr] at hwf hrle; simp only [SegRule.wf] at hwf; simp only [SegRule.stepCost] at hrle
        have hrec := ih c (by omega)
        have hm : (c + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      | cat l r =>
        dsimp only; rw [hr] at hwf; simp only [SegRule.wf] at hwf
        have hl := ih l (by omega); have hr' := ih r (by omega)
        have hml : (l + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        have hmr : (r + 1) * perNode ≤ idx * perNode := Nat.mul_le_mul_right perNode (by omega)
        rw [Nat.add_mul, Nat.one_mul]; simp [perNode] at hl hr' hml hmr ⊢; omega
  have hroot_step := hdown (G.root + 1) G.root G.hroot
  have hroot_le : (G.root + 1) * perNode ≤ G.size * perNode :=
    Nat.mul_le_mul_right perNode (by unfold SegSLP.size; have := G.hroot; omega)
  unfold SegSLP.totalEvalSteps
  have hmul : 4 * G.size * (log2Nat (G.maxReps + 1) + 2) = G.size * perNode + G.size * perNode := by
    dsimp only [perNode]
    have h1 : G.size * (2 * (log2Nat (G.maxReps + 1) + 2)) + G.size * (2 * (log2Nat (G.maxReps + 1) + 2)) =
              2 * (G.size * (2 * (log2Nat (G.maxReps + 1) + 2))) := by omega
    rw [h1, ← Nat.mul_assoc 2 G.size, Nat.mul_comm 2 G.size, Nat.mul_assoc G.size 2,
        ← Nat.mul_assoc 2 2, ← Nat.mul_assoc G.size (2 * 2), Nat.mul_comm G.size (2 * 2)]
  omega

-- Exact DAG depth and symmetric binary-split tree depth:
def ruleDepthFuel (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    match rules[idx]? with
    | some (.shift c _ _) => 1 + ruleDepthFuel rules fuel c
    | some (.repeat c _) => 1 + ruleDepthFuel rules fuel c
    | some (.affineRepeat c _ _ _) => 1 + ruleDepthFuel rules fuel c
    | some (.cat l r) => 1 + max (ruleDepthFuel rules fuel l) (ruleDepthFuel rules fuel r)
    | _ => 0

def ruleDepth (rules : List SegRule) (idx : Nat) : Nat := ruleDepthFuel rules (idx + 1) idx
def SegSLP.dagDepth (G : SegSLP) : Nat := ruleDepth G.rules G.root

def ruleDepthStep (rules : List SegRule) : SegRule → Nat
  | .empty | .single _ | .geomRun _ _ _ _ _ => 0
  | .shift c _ _ | .repeat c _ | .affineRepeat c _ _ _ => 1 + ruleDepth rules c
  | .cat l r => 1 + max (ruleDepth rules l) (ruleDepth rules r)

theorem ruleDepthFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 → ruleDepthFuel rules f1 idx = ruleDepthFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2; cases f2 with
    | zero => omega
    | succ f2 =>
      unfold ruleDepthFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c _ _ | «repeat» c _ | affineRepeat c _ _ _ =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (1 + ·) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem ruleDepth_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    ruleDepth rules idx = ruleDepthStep rules (rules[idx]'hi) := by
  conv => lhs; unfold ruleDepth ruleDepthFuel
  rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c _ _ | «repeat» c _ | affineRepeat c _ _ _ =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    exact congrArg (1 + ·) (ruleDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [ruleDepthStep]
    rw [ruleDepthFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        ruleDepthFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem ruleDepth_eq_of_getElem? {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} {r : SegRule}
    (h : rules[idx]? = some r) : ruleDepth rules idx = ruleDepthStep rules r := by
  have hi : idx < rules.length := by
    by_cases hc : idx < rules.length; exact hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [ruleDepth_eq_of_wf hwf hi]; rw [List.getElem?_eq_getElem hi] at h; injection h with hr; rw [hr]

def symTreeDepthFuel (rules : List SegRule) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    match rules[idx]? with
    | some (.geomRun _ _ _ _ len) => ceilLog2 len + 1
    | some (.shift c _ _) => 1 + symTreeDepthFuel rules fuel c
    | some (.repeat c reps) => ceilLog2 reps + 2 + symTreeDepthFuel rules fuel c
    | some (.affineRepeat c _ _ reps) => ceilLog2 reps + 2 + symTreeDepthFuel rules fuel c
    | some (.cat l r) => 1 + max (symTreeDepthFuel rules fuel l) (symTreeDepthFuel rules fuel r)
    | _ => 0

def symTreeDepth (rules : List SegRule) (idx : Nat) : Nat := symTreeDepthFuel rules (idx + 1) idx
def SegSLP.symDepth (G : SegSLP) : Nat := symTreeDepth G.rules G.root

def symTreeDepthStep (rules : List SegRule) : SegRule → Nat
  | .empty | .single _ => 0
  | .geomRun _ _ _ _ len => ceilLog2 len + 1
  | .shift c _ _ => 1 + symTreeDepth rules c
  | .repeat c reps => ceilLog2 reps + 2 + symTreeDepth rules c
  | .affineRepeat c _ _ reps => ceilLog2 reps + 2 + symTreeDepth rules c
  | .cat l r => 1 + max (symTreeDepth rules l) (symTreeDepth rules r)

theorem symTreeDepthFuel_stable {rules : List SegRule} (hwf : SegRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 → symTreeDepthFuel rules f1 idx = symTreeDepthFuel rules f2 idx := by
  intro f1; induction f1 with
  | zero => intro _ _ h; omega
  | succ f1 ih =>
    intro f2 idx h1 h2; cases f2 with
    | zero => omega
    | succ f2 =>
      unfold symTreeDepthFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | single _ | geomRun _ _ _ _ _ => rfl
        | shift c _ _ =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (1 + ·) (ih f2 c (by omega) (by omega))
        | «repeat» c reps | affineRepeat c _ _ reps =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
          exact congrArg (ceilLog2 reps + 2 + ·) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem symTreeDepth_eq_of_wf {rules : List SegRule} (hwf : SegRulesWF rules) {idx : Nat} (hi : idx < rules.length) :
    symTreeDepth rules idx = symTreeDepthStep rules (rules[idx]'hi) := by
  conv => lhs; unfold symTreeDepth symTreeDepthFuel
  rw [List.getElem?_eq_getElem hi]; have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | single _ | geomRun _ _ _ _ _ => rfl
  | shift c _ _ =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [symTreeDepthStep]
    exact congrArg (1 + ·) (symTreeDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | «repeat» c reps | affineRepeat c _ _ reps =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [symTreeDepthStep]
    exact congrArg (ceilLog2 reps + 2 + ·) (symTreeDepthFuel_stable hwf idx (c + 1) c (by omega) (by omega))
  | cat l r =>
    rw [hr] at hrwf; simp only [SegRule.wf] at hrwf; dsimp only [symTreeDepthStep]
    rw [symTreeDepthFuel_stable hwf idx (l + 1) l (by omega) (by omega),
        symTreeDepthFuel_stable hwf idx (r + 1) r (by omega) (by omega)]; rfl

theorem symTreeDepth_le_dagDepth_mul_log (G : SegSLP) :
    G.symDepth ≤ (G.dagDepth + 1) * (log2Nat (G.maxReps + 1) + 3) := by
  let L := log2Nat (G.maxReps + 1) + 3
  have hgen : ∀ idx < G.rules.length, symTreeDepth G.rules idx ≤ (ruleDepth G.rules idx + 1) * L := by
    intro idx; induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hi
      rw [symTreeDepth_eq_of_wf G.wf hi, ruleDepth_eq_of_wf G.wf hi]
      have hwf := G.wf idx hi
      have hrm : (G.rules[idx]'hi).repsOf ≤ G.maxReps := foldl_max_mem G.rules 1 _ (List.getElem_mem hi)
      cases hr : G.rules[idx]'hi with
      | empty | single _ => simp [symTreeDepthStep, ruleDepthStep]
      | geomRun _ _ _ _ len =>
        rw [hr] at hrm; simp only [SegRule.repsOf] at hrm
        simp only [symTreeDepthStep, ruleDepthStep, Nat.zero_add, Nat.one_mul, L]
        have h1 := ceilLog2_le_log2Nat_succ len
        have h2 := log2Nat_mono (show len + 1 ≤ G.maxReps + 1 by omega)
        omega
      | shift c _ _ =>
        rw [hr] at hwf; simp only [SegRule.wf] at hwf
        simp only [symTreeDepthStep, ruleDepthStep]
        have hrec := ih c hwf (by omega)
        rw [show 1 + ruleDepth G.rules c + 1 = (ruleDepth G.rules c + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        simp only [L] at hrec ⊢; omega
      | «repeat» c reps | affineRepeat c _ _ reps =>
        rw [hr] at hwf hrm; simp only [SegRule.wf] at hwf; simp only [SegRule.repsOf] at hrm
        simp only [symTreeDepthStep, ruleDepthStep]
        have hrec := ih c hwf (by omega)
        have h1 := ceilLog2_le_log2Nat_succ reps
        have h2 := log2Nat_mono (show reps + 1 ≤ G.maxReps + 1 by omega)
        rw [show 1 + ruleDepth G.rules c + 1 = (ruleDepth G.rules c + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        simp only [L] at hrec ⊢; omega
      | cat l r =>
        rw [hr] at hwf; simp only [SegRule.wf] at hwf
        simp only [symTreeDepthStep, ruleDepthStep]
        have hl := ih l hwf.1 (by omega); have hr' := ih r hwf.2 (by omega)
        have hm1 : (ruleDepth G.rules l + 1) * L ≤ (max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1) * L :=
          Nat.mul_le_mul_right L (by omega)
        have hm2 : (ruleDepth G.rules r + 1) * L ≤ (max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1) * L :=
          Nat.mul_le_mul_right L (by omega)
        rw [show 1 + max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1 =
                 (max (ruleDepth G.rules l) (ruleDepth G.rules r) + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        simp only [L] at hl hr' hm1 hm2 ⊢; omega
  exact hgen G.root G.hroot

/-! ============================================================================
    PART 1A (`[机证]`): Exact Domain Splitting (`splitSegsByX`, `sliceSegsX`),
    Breakpoint Counting (`countSlopeChanges`), Compressed Slope-Tag Oracle
    (`buildTags`, `queryConstSlopeGlobal`), & DAG Domain Slicing (`splitRuleByXAux`, `sliceRuleByXAux`)
    ============================================================================ -/

def splitSegsByX : List Seg → DyadPos → List Seg × List Seg
  | [], _ => ([], [])
  | s :: rest, xCut =>
    match xCut.cmp s.dx with
    | .lt => ([⟨xCut, s.logSlope⟩], ⟨s.dx.sub xCut, s.logSlope⟩ :: rest)
    | .eq => ([s], rest)
    | .gt =>
      let (l1, l2) := splitSegsByX rest (xCut.sub s.dx)
      (s :: l1, l2)

theorem evalPtAux_splitSegsByX (l : List Seg) :
    ∀ (xCut x : DyadPos) (yAcc : Option DyadPos),
      evalPtAux ((splitSegsByX l xCut).1 ++ (splitSegsByX l xCut).2) x yAcc = evalPtAux l x yAcc := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons s rest ih =>
    intro xCut x yAcc; unfold splitSegsByX
    cases hc : xCut.cmp s.dx with
    | lt =>
      dsimp only [List.singleton_append]
      have hdx : xCut.add (s.dx.sub xCut) = s.dx := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)
      rw [← evalPtAux_same_slope_merge, hdx]
    | eq => rfl
    | gt =>
      dsimp only [List.cons_append]; unfold evalPtAux
      cases x.cmp s.dx with
      | lt | eq => rfl
      | gt => exact ih (xCut.sub s.dx) (x.sub s.dx) _

theorem segsOptWidth_splitSegsByX (l : List Seg) :
    ∀ (xCut W : DyadPos), segsOptWidth l = some W →
      (xCut.cmp W ≠ .gt → segsOptWidth (splitSegsByX l xCut).1 = some xCut) ∧
      (xCut.cmp W = .lt → segsOptWidth (splitSegsByX l xCut).2 = some (W.sub xCut)) ∧
      (xCut.cmp W ≠ .lt → splitSegsByX l xCut = (l, [])) := by
  induction l with
  | nil => intro _ _ h; simp [segsOptWidth] at h
  | cons s rest ih =>
    intro xCut W hw
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      unfold splitSegsByX
      cases hc : xCut.cmp s.dx with
      | lt => exact ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc
        exact ⟨fun _ => by simp [segsOptWidth, optAddPos, heq], (fun h => by cases h), fun _ => rfl⟩
      | gt => exact ⟨fun h => absurd rfl h, (fun h => by cases h), fun _ => rfl⟩
    | some wrest =>
      simp only [segsOptWidth, hr, optAddPos, Option.some.injEq] at hw; subst hw
      unfold splitSegsByX
      cases hc : xCut.cmp s.dx with
      | lt =>
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := DyadPos.cmp_lt_trans hc (DyadPos.cmp_lt_add_right _ _)
        refine ⟨fun _ => rfl, fun _ => ?_, fun h => absurd hlt_tot h⟩
        simp only [segsOptWidth, hr, optAddPos]; congr 1
        exact (DyadPos.add_sub_right (DyadPos.cmp_flip_lt_gt hc)).symm
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := by rw [heq]; exact DyadPos.cmp_lt_add_right _ _
        refine ⟨fun _ => by simp [segsOptWidth, optAddPos, heq], fun _ => ?_, fun h => absurd hlt_tot h⟩
        rw [hr, heq, DyadPos.add_sub_left]
      | gt =>
        have hrec := ih (xCut.sub s.dx) wrest hr
        have hcmp_tot : xCut.cmp (s.dx.add wrest) = (xCut.sub s.dx).cmp wrest := (DyadPos.cmp_sub_iff hc).symm
        refine ⟨fun hle => ?_, fun hlt => ?_, fun hge => ?_⟩
        · rw [hcmp_tot] at hle; simp only [segsOptWidth, hrec.1 hle, optAddPos]
          congr 1; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        · rw [hcmp_tot] at hlt; rw [hrec.2.1 hlt]; congr 1
          have hgt_r : wrest.cmp (xCut.sub s.dx) = .gt := DyadPos.cmp_flip_lt_gt hlt
          apply DyadPos.add_left_cancel (a := xCut)
          have h1 : xCut.add ((s.dx.add wrest).sub xCut) = s.dx.add wrest := by
            rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt (by rwa [hcmp_tot]))
          have h2 : s.dx.add (xCut.sub s.dx) = xCut := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
          have h3 : (xCut.sub s.dx).add (wrest.sub (xCut.sub s.dx)) = wrest := by
            rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt_r
          rw [h1]; conv => lhs; arg 1; rw [← h2]
          rw [DyadPos.add_assoc, h3]
        · rw [hcmp_tot] at hge; rw [hrec.2.2 hge]

theorem splitSegsByX_append (l1 l2 : List Seg) (xCut : DyadPos) :
    match segsOptWidth l1 with
    | none => splitSegsByX (l1 ++ l2) xCut = splitSegsByX l2 xCut
    | some w1 =>
      match xCut.cmp w1 with
      | .lt => splitSegsByX (l1 ++ l2) xCut = ((splitSegsByX l1 xCut).1, (splitSegsByX l1 xCut).2 ++ l2)
      | .eq => splitSegsByX (l1 ++ l2) xCut = (l1, l2)
      | .gt => splitSegsByX (l1 ++ l2) xCut = (l1 ++ (splitSegsByX l2 (xCut.sub w1)).1, (splitSegsByX l2 (xCut.sub w1)).2) := by
  induction l1 generalizing xCut with
  | nil => rfl
  | cons s rest ih =>
    cases hr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hr; subst hnil
      simp only [segsOptWidth, optAddPos, List.singleton_append]
      cases hc : xCut.cmp s.dx <;> simp [splitSegsByX, hc]
    | some wrest =>
      simp only [segsOptWidth, hr, optAddPos, List.cons_append]
      cases hc1 : xCut.cmp s.dx with
      | lt =>
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := DyadPos.cmp_lt_trans hc1 (DyadPos.cmp_lt_add_right _ _)
        rw [hlt_tot]; simp [splitSegsByX, hc1]
      | eq =>
        have heq := (DyadPos.cmp_eq_iff _ _).mp hc1
        have hlt_tot : xCut.cmp (s.dx.add wrest) = .lt := by rw [heq]; exact DyadPos.cmp_lt_add_right _ _
        rw [hlt_tot]; simp [splitSegsByX, hc1]
      | gt =>
        have hrec := ih (xCut.sub s.dx); rw [hr] at hrec; dsimp only at hrec
        rw [← DyadPos.cmp_sub_iff hc1]
        cases hc2 : (xCut.sub s.dx).cmp wrest with
        | lt | eq => rw [hc2] at hrec; dsimp only at hrec ⊢; unfold splitSegsByX; simp only [hc1, hrec]
        | gt =>
          rw [hc2] at hrec; dsimp only at hrec ⊢
          conv => lhs; unfold splitSegsByX
          simp only [hc1, hrec, DyadPos.sub_sub_eq_sub_add hc1 hc2]

theorem splitSegsByX_shiftSegs (da db : Int) (l : List Seg) :
    ∀ xCut : DyadPos,
      splitSegsByX (shiftSegs da db l) xCut =
      (shiftSegs da db (splitSegsByX l (xCut.scale (-da))).1,
       shiftSegs da db (splitSegsByX l (xCut.scale (-da))).2) := by
  induction l with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro xCut
    change splitSegsByX (⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest) xCut = _
    unfold splitSegsByX
    have hcmp : xCut.cmp (s.dx.scale da) = (xCut.scale (-da)).cmp s.dx := by
      rw [← DyadPos.cmp_scale xCut _ (-da), DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero]
    rw [hcmp]
    cases hc : (xCut.scale (-da)).cmp s.dx with
    | lt =>
      dsimp only [shiftSegs, List.map_cons, List.map_nil]
      congr 1
      · congr 1; congr 1; rw [DyadPos.scale_add_exp, show -da + da = 0 by omega, DyadPos.scale_zero]
      · congr 1; congr 1
        have h1 := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt hc) da
        rw [DyadPos.scale_add_exp, show -da + da = 0 by omega, DyadPos.scale_zero] at h1; exact h1
    | eq => rfl
    | gt =>
      dsimp only
      have hgt_orig : xCut.cmp (s.dx.scale da) = .gt := by rw [hcmp, hc]
      have hsub : (xCut.sub (s.dx.scale da)).scale (-da) = (xCut.scale (-da)).sub s.dx := by
        rw [← DyadPos.sub_scale hgt_orig (-da), DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero]
      rw [ih (xCut.sub (s.dx.scale da)), hsub]; rfl

theorem splitSegsByX_slice_eq (l : List Seg) :
    ∀ (x0 dx : DyadPos),
      (splitSegsByX (splitSegsByX l (x0.add dx)).1 x0).2 = (splitSegsByX (splitSegsByX l x0).2 dx).1 ∧
      (splitSegsByX (splitSegsByX l x0).2 dx).2 = (splitSegsByX l (x0.add dx)).2 := by
  induction l with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    intro x0 dx
    cases hc0 : x0.cmp s.dx with
    | lt =>
      have hsum : x0.add (s.dx.sub x0) = s.dx := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc0)
      have hcmp_sum : (x0.add dx).cmp s.dx = dx.cmp (s.dx.sub x0) := by
        conv => lhs; rw [← hsum]
        exact DyadPos.cmp_add_left x0 dx (s.dx.sub x0)
      cases hc1 : (x0.add dx).cmp s.dx with
      | lt =>
        have hdx_lt : dx.cmp (s.dx.sub x0) = .lt := by rw [← hcmp_sum, hc1]
        have hlt_x0 : x0.cmp (x0.add dx) = .lt := DyadPos.cmp_lt_add_right x0 dx
        simp only [splitSegsByX, hc0, hc1, hlt_x0, hdx_lt, DyadPos.add_sub_left, DyadPos.sub_sub_inner hc1, and_self]
      | eq =>
        have hdx_eq : dx.cmp (s.dx.sub x0) = .eq := by rw [← hcmp_sum, hc1]
        simp only [splitSegsByX, hc0, hc1, hdx_eq, and_self]
      | gt =>
        have hdx_gt : dx.cmp (s.dx.sub x0) = .gt := by rw [← hcmp_sum, hc1]
        simp only [splitSegsByX, hc0, hc1, hdx_gt, DyadPos.sub_sub_right hc0 hdx_gt, and_self]
    | eq =>
      have hx0_eq : x0 = s.dx := (DyadPos.cmp_eq_iff _ _).mp hc0
      have h1 : splitSegsByX (s :: rest) (x0.add dx) =
          (s :: (splitSegsByX rest dx).1, (splitSegsByX rest dx).2) := by
        conv => lhs; unfold splitSegsByX
        simp only [hx0_eq, DyadPos.cmp_gt_add_left, DyadPos.add_sub_left]
      have h2 : splitSegsByX (s :: rest) x0 = ([s], rest) := by
        conv => lhs; unfold splitSegsByX
        simp only [hc0]
      rw [h1, h2]; simp only [splitSegsByX, hc0, and_self]
    | gt =>
      have hgt_sum : (x0.add dx).cmp s.dx = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc0) (DyadPos.cmp_lt_add_right x0 dx))
      have h1 : splitSegsByX (s :: rest) (x0.add dx) =
          (s :: (splitSegsByX rest ((x0.sub s.dx).add dx)).1, (splitSegsByX rest ((x0.sub s.dx).add dx)).2) := by
        conv => lhs; unfold splitSegsByX
        simp only [hgt_sum, DyadPos.add_sub_right hc0]
      have h2 : splitSegsByX (s :: rest) x0 =
          (s :: (splitSegsByX rest (x0.sub s.dx)).1, (splitSegsByX rest (x0.sub s.dx)).2) := by
        conv => lhs; unfold splitSegsByX
        simp only [hc0]
      rw [h1, h2]; dsimp only
      conv => lhs; arg 1; arg 1; unfold splitSegsByX
      simp only [hc0]; exact ih (x0.sub s.dx) dx

theorem splitSegsByX_expandAffineRepeatAux (base : List Seg) (a b : Int) (reps : Nat)
    (wc wTot xCut : DyadPos) (hwc : segsOptWidth base = some wc) (hreps : 1 ≤ reps)
    (hwtot : geomSumSpec wc a reps = some wTot) (hlt : xCut.cmp wTot = .lt) :
    let res := findGeomCopy wc wc a 0 reps xCut none
    let k := res.1
    let xRem := res.2.1
    let sp := splitSegsByX base (xRem.scale (-((k : Int) * a)))
    k < reps ∧
    xRem.cmp (wc.scale ((k : Int) * a)) ≠ .gt ∧
    splitSegsByX (expandAffineRepeatAux base a b 0 reps) xCut =
      (expandAffineRepeatAux base a b 0 k ++ shiftSegs ((k : Int) * a) ((k : Int) * b) sp.1,
       shiftSegs ((k : Int) * a) ((k : Int) * b) sp.2 ++
         shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) := by
  have hfind := liftCopyAux_sound wc wc a 0 reps (log2Nat reps + 1) 0 xCut none (by omega)
    (fun d hd => by
      have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
      rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, hwtot] at hd
      injection hd with hd'; subst hd'; rw [hlt]; intro c; cases c)
  have hinv := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 xCut none
  dsimp only [findGeomCopy] at hfind hinv ⊢
  generalize hres : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 xCut none = res at hfind hinv ⊢
  rcases res with ⟨k, xRem, yAcc'⟩; dsimp only at hfind hinv ⊢
  have hk_lt : k < reps := hfind.1
  have hxRem_le : xRem.cmp (wc.scale ((k : Int) * a)) ≠ .gt := hfind.2.1
  refine ⟨hk_lt, hxRem_le, ?_⟩
  conv => lhs; arg 1; rw [show reps = k + (1 + (reps - k - 1)) by omega, expandAffineRepeatAux_split, expandAffineRepeatAux_split]
  have hcopy : expandAffineRepeatAux base a b (0 + k) 1 = shiftSegs ((k : Int) * a) ((k : Int) * b) base := by
    simp [expandAffineRepeatAux]
  have hsuf : expandAffineRepeatAux base a b (0 + k + 1) (reps - k - 1) =
              shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1)) := by
    rw [shiftSegs_expandAffineRepeatAux_offset]; simp
  rw [hcopy, hsuf]
  have hsp_mid : splitSegsByX (shiftSegs ((k : Int) * a) ((k : Int) * b) base ++
      shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) xRem =
      (shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByX base (xRem.scale (-((k : Int) * a)))).1,
       shiftSegs ((k : Int) * a) ((k : Int) * b) (splitSegsByX base (xRem.scale (-((k : Int) * a)))).2 ++
         shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) := by
    have happ := splitSegsByX_append (shiftSegs ((k : Int) * a) ((k : Int) * b) base)
      (shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) xRem
    have hwk : segsOptWidth (shiftSegs ((k : Int) * a) ((k : Int) * b) base) = some (wc.scale ((k : Int) * a)) := by
      rw [segsOptWidth_shiftSegs, hwc]; rfl
    rw [hwk] at happ; dsimp only at happ
    have hsh := splitSegsByX_shiftSegs ((k : Int) * a) ((k : Int) * b) base xRem
    cases hcx : xRem.cmp (wc.scale ((k : Int) * a)) with
    | gt => exact absurd hcx hxRem_le
    | lt => rw [hcx] at happ; rw [happ, hsh]
    | eq =>
      rw [hcx] at happ; rw [happ]
      have hge := (segsOptWidth_splitSegsByX (shiftSegs ((k : Int) * a) ((k : Int) * b) base) xRem _ hwk).2.2 (by rw [hcx]; intro c; cases c)
      rw [hsh] at hge; injection hge with hL hR; rw [hL, hR]; simp
  have hsp_pref := splitSegsByX_append (expandAffineRepeatAux base a b 0 k)
    (shiftSegs ((k : Int) * a) ((k : Int) * b) base ++
     shiftSegs (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (reps - k - 1))) xCut
  rw [segsOptWidth_expandAffineRepeatAux, hwc] at hsp_pref; simp only [Int.natCast_zero, Int.zero_mul] at hsp_pref
  cases hk0 : k with
  | zero =>
    subst hk0; simp only [geomSumSpec, optScalePos] at hsp_pref hinv; simp only [optAddPos, Option.some.injEq] at hinv
    subst hinv; rw [hsp_pref, hsp_mid]; simp [expandAffineRepeatAux]
  | succ m =>
    subst hk0
    obtain ⟨wPref, wPref_eq⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
    rw [wPref_eq] at hsp_pref hinv
    simp only [geomSumSpec, optScalePos, DyadPos.scale_zero, optAddPos, Option.some.injEq] at hsp_pref hinv
    have hgt_pref : xCut.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRem
    have hsub_pref : xCut.sub wPref = xRem := by rw [← hinv]; exact DyadPos.add_sub_left wPref xRem
    rw [hgt_pref, hsub_pref] at hsp_pref; rw [hsp_pref, hsp_mid]

-- Exact domain slicing `cutPrefixByX` & `sliceSegsX` (including trailing slope-0 ray `[W_l, ∞)`!):
def cutPrefixByX (l : List Seg) (xLen : DyadPos) : List Seg :=
  match segsOptWidth l with
  | none => [⟨xLen, 0⟩]
  | some w =>
    match xLen.cmp w with
    | .gt => l ++ [⟨xLen.sub w, 0⟩]
    | _   => (splitSegsByX l xLen).1

def sliceSegsX (l : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) : List Seg :=
  match xLo with
  | none => cutPrefixByX l xLen
  | some lo => cutPrefixByX (splitSegsByX l lo).2 xLen

theorem segsOptWidth_cutPrefixByX (l : List Seg) (xLen : DyadPos) :
    segsOptWidth (cutPrefixByX l xLen) = some xLen := by
  unfold cutPrefixByX
  cases hw : segsOptWidth l with
  | none => rfl
  | some w =>
    dsimp only
    cases hc : xLen.cmp w with
    | gt =>
      rw [segsOptWidth_append, hw]; simp only [segsOptWidth, optAddPos]
      congr 1; rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
    | lt | eq =>
      exact (segsOptWidth_splitSegsByX l xLen w hw).1 (by rw [hc]; intro c; cases c)

theorem segsOptWidth_sliceSegsX (l : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) :
    segsOptWidth (sliceSegsX l xLo xLen) = some xLen := by
  cases xLo <;> exact segsOptWidth_cutPrefixByX _ xLen

theorem sliceSegsX_ne_nil (l : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) :
    sliceSegsX l xLo xLen ≠ [] := fun h => by
  have hw := segsOptWidth_sliceSegsX l xLo xLen; rw [h] at hw; cases hw

theorem cutPrefixByX_of_le {l : List Seg} {w xLen : DyadPos}
    (hw : segsOptWidth l = some w) (hle : xLen.cmp w ≠ .gt) :
    cutPrefixByX l xLen = (splitSegsByX l xLen).1 := by
  unfold cutPrefixByX; rw [hw]; dsimp only
  cases hc : xLen.cmp w with | gt => exact absurd hc hle | lt | eq => rfl

theorem cutPrefixByX_full {l : List Seg} {w : DyadPos} (hw : segsOptWidth l = some w) :
    cutPrefixByX l w = l := by
  rw [cutPrefixByX_of_le hw (by rw [DyadPos.cmp_self_eq]; intro c; cases c)]
  have hge := (segsOptWidth_splitSegsByX l w w hw).2.2 (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
  rw [hge]

theorem evalPtAux_cutPrefixByX (l : List Seg) (xLen u : DyadPos) (hu : u.cmp xLen ≠ .gt) :
    evalPtAux (cutPrefixByX l xLen) u none = evalPtAux l u none := by
  unfold cutPrefixByX
  cases hw : segsOptWidth l with
  | none =>
    rw [(segsOptWidth_none_iff l).mp hw]
    rw [evalPtAux_head_le ⟨xLen, 0⟩ [] u hu, DyadPos.scale_zero]; rfl
  | some w =>
    dsimp only
    cases hc : xLen.cmp w with
    | gt =>
      rw [evalPtAux_append_split, hw]; dsimp only
      cases huw : u.cmp w with
      | lt | eq => rfl
      | gt =>
        have hle_sub : (u.sub w).cmp (xLen.sub w) ≠ .gt := by
          intro hgt
          have h1 : u.cmp xLen = .gt := by
            rw [← DyadPos.sub_add_cancel hc, DyadPos.add_comm (xLen.sub w) w, ← DyadPos.cmp_sub_iff huw]; exact hgt
          exact hu h1
        rw [evalPtAux_yAcc_eq _ (u.sub w) _, evalPtAux_head_le ⟨xLen.sub w, 0⟩ [] (u.sub w) hle_sub, DyadPos.scale_zero]
        have hsp := evalPtAux_append_split l [] u none
        rw [List.append_nil, hw] at hsp; dsimp only at hsp; rw [huw] at hsp; rw [hsp]; simp only [optAddPos]
        cases segsOptHeight l <;> rfl
    | lt | eq =>
      have hsp := evalPtAux_append_split (splitSegsByX l xLen).1 (splitSegsByX l xLen).2 u none
      rw [evalPtAux_splitSegsByX] at hsp
      have hw1 := (segsOptWidth_splitSegsByX l xLen w hw).1 (by rw [hc]; intro c; cases c)
      rw [hw1] at hsp; dsimp only at hsp; cases hux : u.cmp xLen with
      | gt => exact absurd hux hu
      | lt | eq => rw [hux] at hsp; exact hsp.symm

theorem evalPtAux_sliceSegsX (l : List Seg) (xLo : Option DyadPos) (xLen u : DyadPos) (hu : u.cmp xLen ≠ .gt) :
    match xLo with
    | none => evalPtAux (sliceSegsX l none xLen) u none = evalPtAux l u none
    | some lo => (evalPtAux l lo none).add (evalPtAux (sliceSegsX l (some lo) xLen) u none) = evalPtAux l (lo.add u) none := by
  cases xLo with
  | none => exact evalPtAux_cutPrefixByX l xLen u hu
  | some lo =>
    dsimp only [sliceSegsX]
    rw [evalPtAux_cutPrefixByX (splitSegsByX l lo).2 xLen u hu]
    cases hw : segsOptWidth l with
    | none =>
      rw [(segsOptWidth_none_iff l).mp hw]; rfl
    | some w =>
      cases hc : lo.cmp w with
      | lt | eq =>
        have hw1 := (segsOptWidth_splitSegsByX l lo w hw).1 (by rw [hc]; intro c; cases c)
        have hne1 : (splitSegsByX l lo).1 ≠ [] := fun h => by rw [h] at hw1; cases hw1
        obtain ⟨h1, hh1⟩ := segsOptHeight_some_of_ne_nil hne1
        have hsp_lo := evalPtAux_append_split (splitSegsByX l lo).1 (splitSegsByX l lo).2 lo none
        rw [evalPtAux_splitSegsByX, hw1] at hsp_lo; dsimp only at hsp_lo; rw [DyadPos.cmp_self_eq] at hsp_lo
        have hlo_eq : evalPtAux l lo none = h1 := by
          rw [hsp_lo]; exact evalPtAux_at_width _ lo h1 hw1 hh1
        have hsp_sum := evalPtAux_append_split (splitSegsByX l lo).1 (splitSegsByX l lo).2 (lo.add u) none
        rw [evalPtAux_splitSegsByX, hw1] at hsp_sum; dsimp only at hsp_sum
        rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hh1] at hsp_sum; dsimp only at hsp_sum
        rw [hsp_sum, hlo_eq]; simp only [optAddPos]; rw [evalPtAux_yAcc_eq _ u (some h1)]; rfl
      | gt =>
        have hge := (segsOptWidth_splitSegsByX l lo w hw).2.2 (by rw [hc]; intro c; cases c)
        rw [hge]; dsimp only [evalPtAux]
        have hne : l ≠ [] := fun h => by rw [h] at hw; cases hw
        obtain ⟨hl, hhl⟩ := segsOptHeight_some_of_ne_nil hne
        have h1 := evalPtAux_append_split l [] lo none
        rw [List.append_nil, hw] at h1; dsimp only at h1; rw [hc, hhl] at h1
        have hgt_sum : (lo.add u).cmp w = .gt :=
          DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc) (DyadPos.cmp_lt_add_right lo u))
        have h2 := evalPtAux_append_split l [] (lo.add u) none
        rw [List.append_nil, hw] at h2; dsimp only at h2; rw [hgt_sum, hhl] at h2
        rw [h1, h2]; simp only [optAddPos, evalPtAux, DyadPos.add_assoc, DyadPos.add_sub_right hc]

theorem splitSegsByX_prefix_prefix (l : List Seg) :
    ∀ (x0 dx : DyadPos), (splitSegsByX (splitSegsByX l (x0.add dx)).1 x0).1 = (splitSegsByX l x0).1 := by
  induction l with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro x0 dx
    cases hc0 : x0.cmp s.dx with
    | lt =>
      cases hc1 : (x0.add dx).cmp s.dx with
      | lt =>
        have hlt : x0.cmp (x0.add dx) = .lt := DyadPos.cmp_lt_add_right x0 dx
        simp only [splitSegsByX, hc0, hc1, hlt]
      | eq => simp only [splitSegsByX, hc0, hc1]
      | gt => simp only [splitSegsByX, hc0, hc1]
    | eq =>
      have hx0 : x0 = s.dx := (DyadPos.cmp_eq_iff _ _).mp hc0
      have hgt : (x0.add dx).cmp s.dx = .gt := by rw [← hx0]; exact DyadPos.cmp_gt_add_left x0 dx
      simp only [splitSegsByX, hc0, hgt]
    | gt =>
      have hgt : (x0.add dx).cmp s.dx = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc0) (DyadPos.cmp_lt_add_right x0 dx))
      simp only [splitSegsByX, hc0, hgt, DyadPos.add_sub_right hc0]
      exact congrArg (s :: ·) (ih (x0.sub s.dx) dx)

theorem splitSegsByX_cutPrefixByX_add (l : List Seg) (h1 h2 : DyadPos) :
    splitSegsByX (cutPrefixByX l (h1.add h2)) h1 =
    (cutPrefixByX l h1, cutPrefixByX (splitSegsByX l h1).2 h2) := by
  unfold cutPrefixByX
  cases hw : segsOptWidth l with
  | none =>
    rw [(segsOptWidth_none_iff l).mp hw]
    simp only [splitSegsByX, DyadPos.cmp_lt_add_right, DyadPos.add_sub_left, segsOptWidth]
  | some w =>
    dsimp only
    cases hc1 : h1.cmp w with
    | lt =>
      have hw2 := (segsOptWidth_splitSegsByX l h1 w hw).2.1 hc1
      rw [hw2]; dsimp only
      have hcmp_sum : (h1.add h2).cmp w = h2.cmp (w.sub h1) := by
        have hs : h1.add (w.sub h1) = w := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc1)
        conv => lhs; rw [← hs]
        exact DyadPos.cmp_add_left h1 h2 (w.sub h1)
      cases hc2 : (h1.add h2).cmp w with
      | lt =>
        have hh2 : h2.cmp (w.sub h1) = .lt := by rw [← hcmp_sum, hc2]
        rw [hh2]; dsimp only
        exact Prod.ext (splitSegsByX_prefix_prefix l h1 h2) (splitSegsByX_slice_eq l h1 h2).1
      | eq =>
        have hh2 : h2.cmp (w.sub h1) = .eq := by rw [← hcmp_sum, hc2]
        rw [hh2]; dsimp only
        have hge := (segsOptWidth_splitSegsByX l (h1.add h2) w hw).2.2 (by rw [hc2]; intro c; cases c)
        rw [hge]; dsimp only
        have hge2 := (segsOptWidth_splitSegsByX (splitSegsByX l h1).2 h2 (w.sub h1) hw2).2.2 (by rw [hh2]; intro c; cases c)
        rw [hge2]
      | gt =>
        have hh2 : h2.cmp (w.sub h1) = .gt := by rw [← hcmp_sum, hc2]
        rw [hh2]; dsimp only
        have happ := splitSegsByX_append l [⟨(h1.add h2).sub w, 0⟩] h1
        rw [hw] at happ; dsimp only at happ; rw [hc1] at happ; rw [happ]
        congr 1; congr 1; congr 1; congr 1
        exact (DyadPos.sub_sub_right hc1 hh2).symm
    | eq =>
      have hge := (segsOptWidth_splitSegsByX l h1 w hw).2.2 (by rw [hc1]; intro c; cases c)
      have heq := (DyadPos.cmp_eq_iff h1 w).mp hc1
      have hgt : (h1.add h2).cmp w = .gt := by rw [← heq]; exact DyadPos.cmp_gt_add_left h1 h2
      rw [hge, hgt]; simp only [segsOptWidth]
      have happ := splitSegsByX_append l [⟨(h1.add h2).sub w, 0⟩] h1
      rw [hw] at happ; dsimp only at happ; rw [hc1] at happ; rw [happ, heq, DyadPos.add_sub_left]
    | gt =>
      have hge := (segsOptWidth_splitSegsByX l h1 w hw).2.2 (by rw [hc1]; intro c; cases c)
      have hgt : (h1.add h2).cmp w = .gt :=
        DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc1) (DyadPos.cmp_lt_add_right h1 h2))
      rw [hge, hgt]; simp only [segsOptWidth]
      have happ := splitSegsByX_append l [⟨(h1.add h2).sub w, 0⟩] h1
      rw [hw] at happ; dsimp only at happ; rw [hc1] at happ; rw [happ]
      simp only [splitSegsByX, DyadPos.add_sub_right hc1, DyadPos.cmp_lt_add_right, DyadPos.add_sub_left]

theorem splitSegsByX_sliceSegsX_add (l : List Seg) (xLo : Option DyadPos) (h1 h2 : DyadPos) :
    splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1 =
    (sliceSegsX l xLo h1, sliceSegsX l (optAddPos xLo (some h1)) h2) := by
  cases xLo with
  | none => exact splitSegsByX_cutPrefixByX_add l h1 h2
  | some lo =>
    simp only [sliceSegsX, optAddPos]
    rw [splitSegsByX_cutPrefixByX_add (splitSegsByX l lo).2 h1 h2, (splitSegsByX_slice_eq l lo h1).2]

theorem sliceSegsX_full {l : List Seg} {w : DyadPos} (hw : segsOptWidth l = some w) :
    sliceSegsX l none w = l := cutPrefixByX_full hw

theorem sliceSegsX_shiftSegs (da db : Int) (l : List Seg) (xLo : Option DyadPos) (xLen w : DyadPos)
    (hw : segsOptWidth l = some w) (hle : (optAddRight xLo xLen).cmp (w.scale da) ≠ .gt) :
    sliceSegsX (shiftSegs da db l) xLo xLen =
    shiftSegs da db (sliceSegsX l (optScalePos (-da) xLo) (xLen.scale (-da))) := by
  cases xLo with
  | none =>
    simp only [sliceSegsX, optScalePos, optAddRight] at hle ⊢
    have hw_sh : segsOptWidth (shiftSegs da db l) = some (w.scale da) := by rw [segsOptWidth_shiftSegs, hw]; rfl
    have hle' : (xLen.scale (-da)).cmp w ≠ .gt := by
      have hsc := DyadPos.cmp_scale xLen (w.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
      rw [hsc]; exact hle
    rw [cutPrefixByX_of_le hw_sh hle, cutPrefixByX_of_le hw hle', splitSegsByX_shiftSegs]
  | some lo =>
    simp only [sliceSegsX, optScalePos, optAddRight] at hle ⊢
    have hlt_lo : lo.cmp (w.scale da) = .lt :=
      DyadPos.cmp_lt_le_trans (DyadPos.cmp_lt_add_right lo xLen) hle
    have hlt_lo' : (lo.scale (-da)).cmp w = .lt := by
      have hsc := DyadPos.cmp_scale lo (w.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
      rw [hsc]; exact hlt_lo
    have hw_sh : segsOptWidth (shiftSegs da db l) = some (w.scale da) := by rw [segsOptWidth_shiftSegs, hw]; rfl
    have hw2_sh := (segsOptWidth_splitSegsByX (shiftSegs da db l) lo (w.scale da) hw_sh).2.1 hlt_lo
    have hw2 := (segsOptWidth_splitSegsByX l (lo.scale (-da)) w hw).2.1 hlt_lo'
    have hle_rem : xLen.cmp ((w.scale da).sub lo) ≠ .gt := by
      have hsum : lo.add ((w.scale da).sub lo) = w.scale da := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
      rw [← DyadPos.cmp_add_left lo xLen _, hsum]; exact hle
    have hle_rem' : (xLen.scale (-da)).cmp (w.sub (lo.scale (-da))) ≠ .gt := by
      have hsub := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt hlt_lo) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsub
      rw [hsub, DyadPos.cmp_scale]; exact hle_rem
    rw [cutPrefixByX_of_le hw2_sh hle_rem, cutPrefixByX_of_le hw2 hle_rem',
        splitSegsByX_shiftSegs, splitSegsByX_shiftSegs]

theorem sliceSegsX_append_cases (l1 l2 : List Seg) (w1 : DyadPos) (hw1 : segsOptWidth l1 = some w1)
    (xLo : Option DyadPos) (xLen : DyadPos) :
    match (optAddRight xLo xLen).cmp w1 with
    | .lt | .eq => sliceSegsX (l1 ++ l2) xLo xLen = sliceSegsX l1 xLo xLen
    | .gt =>
      match xLo with
      | none => sliceSegsX (l1 ++ l2) none xLen = l1 ++ sliceSegsX l2 none (xLen.sub w1)
      | some lo =>
        match lo.cmp w1 with
        | .gt => sliceSegsX (l1 ++ l2) (some lo) xLen = sliceSegsX l2 (some (lo.sub w1)) xLen
        | .eq => sliceSegsX (l1 ++ l2) (some lo) xLen = sliceSegsX l2 none xLen
        | .lt => sliceSegsX (l1 ++ l2) (some lo) xLen =
                   sliceSegsX l1 (some lo) (w1.sub lo) ++ sliceSegsX l2 none ((lo.add xLen).sub w1) := by
  cases hEnd : (optAddRight xLo xLen).cmp w1 with
  | lt | eq =>
    have hle_end : (optAddRight xLo xLen).cmp w1 ≠ .gt := by rw [hEnd]; intro c; cases c
    cases xLo with
    | none =>
      simp only [sliceSegsX, optAddRight] at hle_end ⊢
      rw [cutPrefixByX_of_le hw1 hle_end]
      have happ := splitSegsByX_append l1 l2 xLen
      rw [hw1] at happ; dsimp only at happ
      cases hw2 : segsOptWidth l2 with
      | none => rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil]; exact cutPrefixByX_of_le hw1 hle_end
      | some w2 =>
        have hlt_tot : xLen.cmp (w1.add w2) = .lt := DyadPos.cmp_le_lt_trans hle_end (DyadPos.cmp_lt_add_right w1 w2)
        have hwtot : segsOptWidth (l1 ++ l2) = some (w1.add w2) := by rw [segsOptWidth_append, hw1, hw2]; rfl
        rw [cutPrefixByX_of_le hwtot (by rw [hlt_tot]; intro c; cases c)]
        cases hx1 : xLen.cmp w1 with
        | gt => exact absurd hx1 hle_end
        | lt => rw [hx1] at happ; rw [happ]
        | eq =>
          rw [hx1] at happ; rw [happ]
          have hge := (segsOptWidth_splitSegsByX l1 xLen w1 hw1).2.2 (by rw [hx1]; intro c; cases c)
          rw [hge]
    | some lo =>
      simp only [sliceSegsX, optAddRight] at hle_end ⊢
      have hlt_lo : lo.cmp w1 = .lt := DyadPos.cmp_lt_le_trans (DyadPos.cmp_lt_add_right lo xLen) hle_end
      have happ := splitSegsByX_append l1 l2 lo; rw [hw1] at happ; dsimp only at happ; rw [hlt_lo] at happ
      rw [happ]; dsimp only
      have hw1r := (segsOptWidth_splitSegsByX l1 lo w1 hw1).2.1 hlt_lo
      have hle_rem : xLen.cmp (w1.sub lo) ≠ .gt := by
        have hs : lo.add (w1.sub lo) = w1 := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
        rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hle_end
      rw [cutPrefixByX_of_le hw1r hle_rem]
      cases hw2 : segsOptWidth l2 with
      | none => rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil]; exact cutPrefixByX_of_le hw1r hle_rem
      | some w2 =>
        have hwtot : segsOptWidth ((splitSegsByX l1 lo).2 ++ l2) = some ((w1.sub lo).add w2) := by
          rw [segsOptWidth_append, hw1r, hw2]; rfl
        have hlt_tot : xLen.cmp ((w1.sub lo).add w2) = .lt :=
          DyadPos.cmp_le_lt_trans hle_rem (DyadPos.cmp_lt_add_right _ _)
        rw [cutPrefixByX_of_le hwtot (by rw [hlt_tot]; intro c; cases c)]
        have happ2 := splitSegsByX_append (splitSegsByX l1 lo).2 l2 xLen; rw [hw1r] at happ2; dsimp only at happ2
        cases hx : xLen.cmp (w1.sub lo) with
        | gt => exact absurd hx hle_rem
        | lt => rw [hx] at happ2; rw [happ2]
        | eq =>
          rw [hx] at happ2; rw [happ2]
          have hge := (segsOptWidth_splitSegsByX _ xLen (w1.sub lo) hw1r).2.2 (by rw [hx]; intro c; cases c)
          rw [hge]
  | gt =>
    cases xLo with
    | none =>
      simp only [optAddRight] at hEnd
      have hcat : sliceSegsX (l1 ++ l2) none xLen = l1 ++ cutPrefixByX l2 (xLen.sub w1) := by
        unfold sliceSegsX cutPrefixByX
        cases hw2 : segsOptWidth l2 with
        | none =>
          rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil, hw1]; dsimp only; rw [hEnd]
        | some w2 =>
          rw [segsOptWidth_append, hw1, hw2]; simp only [optAddPos]
          rw [← DyadPos.cmp_sub_iff hEnd]
          cases hc2 : (xLen.sub w1).cmp w2 with
          | gt =>
            dsimp only; rw [List.append_assoc, ← DyadPos.sub_sub_eq_sub_add hEnd hc2]
          | lt | eq =>
            dsimp only
            have happ := splitSegsByX_append l1 l2 xLen; rw [hw1] at happ; dsimp only at happ; rw [hEnd] at happ; rw [happ]
      exact hcat
    | some lo =>
      simp only [optAddRight] at hEnd
      have happ := splitSegsByX_append l1 l2 lo; rw [hw1] at happ; dsimp only at happ
      dsimp only
      cases hlo : lo.cmp w1 with
      | gt => rw [hlo] at happ; dsimp only at happ ⊢; simp only [sliceSegsX, happ]
      | eq => rw [hlo] at happ; dsimp only at happ ⊢; simp only [sliceSegsX, happ]
      | lt =>
        rw [hlo] at happ; dsimp only at happ ⊢; simp only [sliceSegsX, happ]
        have hw1r := (segsOptWidth_splitSegsByX l1 lo w1 hw1).2.1 hlo
        have hgt_rem : xLen.cmp (w1.sub lo) = .gt := by
          have hs : lo.add (w1.sub lo) = w1 := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo)
          rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
        have hsub_eq : xLen.sub (w1.sub lo) = (lo.add xLen).sub w1 := DyadPos.sub_sub_right hlo hgt_rem
        rw [cutPrefixByX_full hw1r, ← hsub_eq]
        unfold cutPrefixByX
        cases hw2 : segsOptWidth l2 with
        | none =>
          rw [(segsOptWidth_none_iff l2).mp hw2, List.append_nil, hw1r]; dsimp only; rw [hgt_rem]
        | some w2 =>
          rw [segsOptWidth_append, hw1r, hw2]; simp only [optAddPos]
          rw [← DyadPos.cmp_sub_iff hgt_rem]
          cases hc2 : (xLen.sub (w1.sub lo)).cmp w2 with
          | gt => dsimp only; rw [List.append_assoc, ← DyadPos.sub_sub_eq_sub_add hgt_rem hc2]
          | lt | eq =>
            dsimp only
            have happ2 := splitSegsByX_append (splitSegsByX l1 lo).2 l2 xLen
            rw [hw1r] at happ2; dsimp only at happ2; rw [hgt_rem] at happ2; rw [happ2]

-- =============================================================================
-- Breakpoint Counting (`countSlopeChanges`) & Constant-Slope Lemmas
-- =============================================================================

def countSlopeChangesAux (prev : Int) : List Seg → Nat
  | [] => 0
  | s :: rest => (if s.logSlope = prev then 0 else 1) + countSlopeChangesAux s.logSlope rest

def countSlopeChanges : List Seg → Nat
  | [] => 0
  | s :: rest => countSlopeChangesAux s.logSlope rest

theorem countSlopeChangesAux_zero_iff (prev : Int) (l : List Seg) :
    countSlopeChangesAux prev l = 0 ↔ ∀ s ∈ l, s.logSlope = prev := by
  induction l generalizing prev with
  | nil => simp [countSlopeChangesAux]
  | cons a as ih =>
    unfold countSlopeChangesAux
    constructor
    · intro h s hs
      have ha : a.logSlope = prev := by by_cases he : a.logSlope = prev; exact he; simp [he] at h
      have hrest : countSlopeChangesAux a.logSlope as = 0 := by simp [ha] at h; rw [ha]; exact h
      cases hs with
      | head => exact ha
      | tail _ hm => rw [← ha]; exact (ih a.logSlope).mp hrest s hm
    · intro hall
      have ha : a.logSlope = prev := hall a (List.Mem.head _)
      simp only [ha, ↓reduceIte, Nat.zero_add]
      exact (ih prev).mpr (fun s hm => hall s (List.Mem.tail _ hm))

theorem countSlopeChanges_zero_iff (l : List Seg) :
    countSlopeChanges l = 0 ↔ ∀ s ∈ l, s.logSlope = headSlope l := by
  cases l with
  | nil => simp [countSlopeChanges]
  | cons a as =>
    simp only [countSlopeChanges, headSlope, countSlopeChangesAux_zero_iff]
    constructor
    · intro h s hs; cases hs with | head => rfl | tail _ hm => exact h s hm
    · intro h s hm; exact h s (List.Mem.tail _ hm)

theorem countSlopeChanges_of_all_eq {l : List Seg} {sl : Int} (h : ∀ s ∈ l, s.logSlope = sl) :
    countSlopeChanges l = 0 := by
  rw [countSlopeChanges_zero_iff]
  cases l with
  | nil => intro _ hm; cases hm
  | cons a as =>
    have ha := h a (List.Mem.head _)
    intro s hs; simp only [headSlope]; rw [ha]; exact h s hs

theorem countSlopeChanges_pos_of_two_diff {l : List Seg} {s1 s2 : Seg}
    (h1 : s1 ∈ l) (h2 : s2 ∈ l) (hne : s1.logSlope ≠ s2.logSlope) :
    1 ≤ countSlopeChanges l := by
  by_cases hz : countSlopeChanges l = 0
  · exfalso
    have hall := (countSlopeChanges_zero_iff l).mp hz
    exact hne ((hall s1 h1).trans (hall s2 h2).symm)
  · omega

theorem countSlopeChangesAux_append (prev : Int) (l1 l2 : List Seg) :
    countSlopeChangesAux prev l1 + countSlopeChanges l2 ≤ countSlopeChangesAux prev (l1 ++ l2) := by
  induction l1 generalizing prev with
  | nil =>
    simp only [List.nil_append, countSlopeChangesAux, Nat.zero_add]
    cases l2 with
    | nil => simp [countSlopeChanges, countSlopeChangesAux]
    | cons a as => simp only [countSlopeChanges, countSlopeChangesAux]; omega
  | cons a as ih =>
    simp only [List.cons_append, countSlopeChangesAux]
    have h := ih a.logSlope; omega

theorem countSlopeChanges_append (l1 l2 : List Seg) :
    countSlopeChanges l1 + countSlopeChanges l2 ≤ countSlopeChanges (l1 ++ l2) := by
  cases l1 with
  | nil => simp [countSlopeChanges]
  | cons a as =>
    simp only [List.cons_append, countSlopeChanges]
    exact countSlopeChangesAux_append a.logSlope as l2

theorem countSlopeChanges_shiftSegs (da db : Int) (l : List Seg) :
    countSlopeChanges (shiftSegs da db l) = countSlopeChanges l := by
  have haux : ∀ prev xs, countSlopeChangesAux (prev + db) (shiftSegs da db xs) = countSlopeChangesAux prev xs := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl
    | cons a as ih =>
      simp only [shiftSegs, List.map_cons, countSlopeChangesAux] at ih ⊢
      have heq : (a.logSlope + db = prev + db) ↔ (a.logSlope = prev) := by omega
      by_cases h : a.logSlope = prev
      · have h' : a.logSlope + db = prev + db := heq.mpr h
        simp only [h, ↓reduceIte, ih]
      · have h' : ¬ (a.logSlope + db = prev + db) := fun k => h (heq.mp k)
        simp only [h, h', ↓reduceIte, ih]
  cases l with
  | nil => rfl
  | cons a as => simp only [shiftSegs, List.map_cons, countSlopeChanges]; exact haux a.logSlope as

theorem splitSegsByX_fst_head_slope (s : Seg) (rest : List Seg) (xCut : DyadPos) :
    ∃ a as, (splitSegsByX (s :: rest) xCut).1 = a :: as ∧ a.logSlope = s.logSlope := by
  unfold splitSegsByX
  cases xCut.cmp s.dx with
  | lt => exact ⟨⟨xCut, s.logSlope⟩, [], rfl, rfl⟩
  | eq => exact ⟨s, [], rfl, rfl⟩
  | gt => exact ⟨s, (splitSegsByX rest (xCut.sub s.dx)).1, rfl, rfl⟩

theorem countSlopeChanges_splitSegsByX_le (l : List Seg) :
    ∀ xCut : DyadPos,
      countSlopeChanges (splitSegsByX l xCut).1 + countSlopeChanges (splitSegsByX l xCut).2 ≤
      countSlopeChanges l := by
  induction l with
  | nil => intro _; simp [splitSegsByX, countSlopeChanges]
  | cons s rest ih =>
    intro xCut; unfold splitSegsByX
    cases xCut.cmp s.dx with
    | lt => simp [countSlopeChanges, countSlopeChangesAux]
    | eq =>
      simp only [countSlopeChanges, countSlopeChangesAux, Nat.zero_add]
      cases rest with
      | nil => simp
      | cons t ts => simp only [countSlopeChangesAux]; omega
    | gt =>
      dsimp only
      have hrec := ih (xCut.sub s.dx)
      cases rest with
      | nil => simp [splitSegsByX, countSlopeChanges, countSlopeChangesAux]
      | cons t ts =>
        rcases splitSegsByX_fst_head_slope t ts (xCut.sub s.dx) with ⟨a, as, hEq, hsl⟩
        rw [hEq] at hrec ⊢
        simp only [countSlopeChanges, countSlopeChangesAux, hsl] at hrec ⊢
        omega

theorem countSlopeChanges_sliceSegsX_add_le (l : List Seg) (xLo : Option DyadPos) (h1 h2 : DyadPos) :
    countSlopeChanges (sliceSegsX l xLo h1) + countSlopeChanges (sliceSegsX l (optAddPos xLo (some h1)) h2) ≤
    countSlopeChanges (sliceSegsX l xLo (h1.add h2)) := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have hle := countSlopeChanges_splitSegsByX_le (sliceSegsX l xLo (h1.add h2)) h1
  rw [hsp] at hle; exact hle

theorem evalPtAux_of_all_slope (l : List Seg) (sl : Int) :
    ∀ (w u : DyadPos), segsOptWidth l = some w → (∀ s ∈ l, s.logSlope = sl) → u.cmp w ≠ .gt →
      evalPtAux l u none = u.scale sl := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w u hw hall hle
    have hs : s.logSlope = sl := hall s (List.Mem.head _)
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      rw [evalPtAux_head_le s [] u hle, hs]
    | some wr =>
      simp only [segsOptWidth, hwr, optAddPos, Option.some.injEq] at hw; subst hw
      cases hc : u.cmp s.dx with
      | lt | eq => rw [evalPtAux_head_le s rest u (by rw [hc]; intro c; cases c), hs]
      | gt =>
        have hsum : s.dx.add (u.sub s.dx) = u := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        have hle_r : (u.sub s.dx).cmp wr ≠ .gt := by rw [DyadPos.cmp_sub_iff hc]; exact hle
        conv => lhs; rw [← hsum]
        rw [evalPtAux_head_gt, hs, ih wr (u.sub s.dx) hwr (fun t ht => hall t (List.Mem.tail _ ht)) hle_r,
            ← DyadPos.scale_add, hsum]

-- =============================================================================
-- Compressed `SlopeTag` Table & `queryConstSlopeGlobal` (ZERO Unrolling of `G1`!)
-- =============================================================================

inductive SlopeTag where
  | empty
  | uniform (s : Int)
  | mixed
  deriving DecidableEq, Repr

def combineTag : SlopeTag → SlopeTag → SlopeTag
  | .empty, t => t
  | t, .empty => t
  | .uniform s1, .uniform s2 => if s1 = s2 then .uniform s1 else .mixed
  | _, _ => .mixed

def computeRuleTag (tags : List SlopeTag) : SegRule → SlopeTag
  | .empty => .empty
  | .single s => .uniform s.logSlope
  | .geomRun _ _ s0 b len =>
    if len = 0 then .empty else if len = 1 ∨ b = 0 then .uniform s0 else .mixed
  | .shift c _ db =>
    match tags[c]? with
    | some .empty => .empty
    | some (.uniform s) => .uniform (s + db)
    | _ => .mixed
  | .repeat c reps =>
    if reps = 0 then .empty
    else match tags[c]? with | some t => t | none => .empty
  | .affineRepeat c _ b reps =>
    if reps = 0 then .empty
    else match tags[c]? with
      | some .empty => .empty
      | some (.uniform s) => if reps = 1 ∨ b = 0 then .uniform s else .mixed
      | _ => .mixed
  | .cat l r => combineTag (tags[l]?.getD .empty) (tags[r]?.getD .empty)

def buildTagsAux : List SegRule → List SlopeTag → List SlopeTag
  | [], acc => acc
  | r :: rs, acc => buildTagsAux rs (acc ++ [computeRuleTag acc r])

def buildTags (rules : List SegRule) : List SlopeTag := buildTagsAux rules []

def SlopeTagSpec (t : SlopeTag) (l : List Seg) : Prop :=
  match t with
  | .empty => l = []
  | .uniform s => l ≠ [] ∧ ∀ seg ∈ l, seg.logSlope = s
  | .mixed => 1 ≤ countSlopeChanges l

theorem buildTagsAux_length (rs : List SegRule) (acc : List SlopeTag) :
    (buildTagsAux rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [buildTagsAux]
  | cons r rs ih => simp [buildTagsAux, ih]; omega

theorem expandAffineRepeatAux_nil (a b : Int) (j n : Nat) :
    expandAffineRepeatAux [] a b j n = [] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [expandAffineRepeatAux, shiftSegs, ih]

theorem expandAffineRepeatAux_ne_nil {base : List Seg} (hne : base ≠ []) (a b : Int) (j : Nat) {n : Nat} (hn : 1 ≤ n) :
    expandAffineRepeatAux base a b j n ≠ [] := by
  cases n with
  | zero => omega
  | succ m =>
    unfold expandAffineRepeatAux; intro h
    have h1 := List.append_eq_nil_iff.mp h
    cases base with
    | nil => exact hne rfl
    | cons _ _ => simp [shiftSegs] at h1

theorem mem_shiftSegs_iff {da db : Int} {l : List Seg} {s : Seg} :
    s ∈ shiftSegs da db l ↔ ∃ t ∈ l, s = ⟨t.dx.scale da, t.logSlope + db⟩ := by
  unfold shiftSegs; rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

theorem all_slope_expandAffineRepeatAux_zero {base : List Seg} {s0 : Int}
    (hall : ∀ seg ∈ base, seg.logSlope = s0) (a : Int) (j n : Nat) :
    ∀ seg ∈ expandAffineRepeatAux base a 0 j n, seg.logSlope = s0 := by
  induction n generalizing j with
  | zero => intro _ hm; cases hm
  | succ n ih =>
    intro seg hm; unfold expandAffineRepeatAux at hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases mem_shiftSegs_iff.mp h1 with ⟨t, ht, rfl⟩
      simp only [Int.mul_zero, Int.add_zero]; exact hall t ht
    · exact ih (j + 1) seg h2

theorem countSlopeChanges_expandAffineRepeatAux_ge {base : List Seg} (a b : Int) (j : Nat) {n : Nat} (hn : 1 ≤ n) :
    countSlopeChanges base ≤ countSlopeChanges (expandAffineRepeatAux base a b j n) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold expandAffineRepeatAux
    have h := countSlopeChanges_append (shiftSegs ((j : Int) * a) ((j : Int) * b) base) (expandAffineRepeatAux base a b (j + 1) m)
    rw [countSlopeChanges_shiftSegs] at h; omega

theorem countSlopeChanges_expandAffineRepeatAux_mixed {base : List Seg} {s0 : Int}
    (hne : base ≠ []) (hall : ∀ seg ∈ base, seg.logSlope = s0) (a b : Int) (hb : b ≠ 0) (j : Nat) {n : Nat} (hn : 2 ≤ n) :
    1 ≤ countSlopeChanges (expandAffineRepeatAux base a b j n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      cases base with
      | nil => exact absurd rfl hne
      | cons t ts =>
        have ht : t.logSlope = s0 := hall t (List.Mem.head _)
        let seg1 : Seg := ⟨t.dx.scale ((j : Int) * a), t.logSlope + (j : Int) * b⟩
        let seg2 : Seg := ⟨t.dx.scale (((j + 1 : Nat) : Int) * a), t.logSlope + ((j + 1 : Nat) : Int) * b⟩
        have hmem1 : seg1 ∈ expandAffineRepeatAux (t :: ts) a b j (k + 2) := by
          unfold expandAffineRepeatAux; apply List.mem_append_left
          simp only [shiftSegs, List.map_cons]; exact List.Mem.head _
        have hmem2 : seg2 ∈ expandAffineRepeatAux (t :: ts) a b j (k + 2) := by
          unfold expandAffineRepeatAux; apply List.mem_append_right
          unfold expandAffineRepeatAux; apply List.mem_append_left
          simp only [shiftSegs, List.map_cons]; exact List.Mem.head _
        apply countSlopeChanges_pos_of_two_diff hmem1 hmem2
        dsimp only [seg1, seg2]
        have heq : ((j + 1 : Nat) : Int) * b = (j : Int) * b + b := by rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        omega

theorem combineTag_spec {t1 t2 : SlopeTag} {l1 l2 : List Seg}
    (h1 : SlopeTagSpec t1 l1) (h2 : SlopeTagSpec t2 l2) :
    SlopeTagSpec (combineTag t1 t2) (l1 ++ l2) := by
  cases t1 with
  | empty => simp only [SlopeTagSpec] at h1; subst h1; simpa [combineTag] using h2
  | uniform s1 =>
    cases t2 with
    | empty => simp only [SlopeTagSpec] at h2; subst h2; simpa [combineTag] using h1
    | uniform s2 =>
      simp only [SlopeTagSpec] at h1 h2
      unfold combineTag
      by_cases he : s1 = s2
      · subst he; simp only [↓reduceIte, SlopeTagSpec]
        refine ⟨fun h => h1.1 (List.append_eq_nil_iff.mp h).1, fun seg hm => ?_⟩
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact h1.2 seg hm1
        · exact h2.2 seg hm2
      · simp only [he, ↓reduceIte, SlopeTagSpec]
        cases l1 with
        | nil => exact absurd rfl h1.1
        | cons a as =>
          cases l2 with
          | nil => exact absurd rfl h2.1
          | cons b bs =>
            apply countSlopeChanges_pos_of_two_diff (s1 := a) (s2 := b)
              (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
            rw [h1.2 a (List.Mem.head _), h2.2 b (List.Mem.head _)]; exact he
    | mixed =>
      simp only [combineTag, SlopeTagSpec] at h2 ⊢
      have := countSlopeChanges_append l1 l2; omega
  | mixed =>
    cases t2 <;> (simp only [combineTag, SlopeTagSpec] at h1 ⊢; have := countSlopeChanges_append l1 l2; omega)

theorem buildTags_sound (rules : List SegRule) (hwf : SegRulesWF rules) :
    (buildTags rules).length = rules.length ∧
    ∀ i < rules.length, ∃ t, (buildTags rules)[i]? = some t ∧ SlopeTagSpec t (expandRule rules i) := by
  have hgen : ∀ (rs pref : List SegRule) (acc : List SlopeTag),
      pref ++ rs = rules → acc.length = pref.length →
      (∀ i < pref.length, ∃ t, acc[i]? = some t ∧ SlopeTagSpec t (expandRule rules i)) →
      ∀ i < rules.length, ∃ t, (buildTagsAux rs acc)[i]? = some t ∧ SlopeTagSpec t (expandRule rules i) := by
    intro rs; induction rs with
    | nil =>
      intro pref acc heq _ hacc i hi; simp only [List.append_nil] at heq; subst heq; exact hacc i hi
    | cons r rs ih =>
      intro pref acc heq hlen hacc
      have hidx_lt : pref.length < rules.length := by rw [← heq]; simp
      have hget_r : rules[pref.length]'hidx_lt = r := by
        have : (pref ++ r :: rs)[pref.length]'(by simp) = r := by simp
        simpa [heq] using this
      have hwf_r : r.wf pref.length := by rw [← hget_r]; exact hwf pref.length hidx_lt
      have htag_r : SlopeTagSpec (computeRuleTag acc r) (expandRule rules pref.length) := by
        rw [expandRule_eq_of_wf hwf hidx_lt, hget_r]
        cases r with
        | empty => rfl
        | single s =>
          simp only [computeRuleTag, SlopeTagSpec, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
          intro seg hm; cases hm with | head => rfl | tail _ h => cases h
        | geomRun dx0 a s0 b len =>
          dsimp only [computeRuleTag]; rw [expandGeomRunAux_eq_affineRepeat]
          by_cases h0 : len = 0
          · subst h0; simp [SlopeTagSpec, expandAffineRepeatAux]
          · simp only [h0, ↓reduceIte]
            by_cases h1 : len = 1 ∨ b = 0
            · simp only [h1, ↓reduceIte, SlopeTagSpec]
              refine ⟨expandAffineRepeatAux_ne_nil (by simp) a b 0 (by omega), fun seg hm => ?_⟩
              rcases h1 with rfl | rfl
              · simp only [expandAffineRepeatAux, shiftSegs, List.map_cons, List.map_nil, List.append_nil,
                           Int.natCast_zero, Int.zero_mul, Int.add_zero] at hm
                cases hm with | head => rfl | tail _ h => cases h
              · exact all_slope_expandAffineRepeatAux_zero (fun u hu => by cases hu with | head => rfl | tail _ h => cases h) a 0 len seg hm
            · simp only [h1, ↓reduceIte, SlopeTagSpec]
              have hge2 : 2 ≤ len := by omega
              have hne0 : b ≠ 0 := fun hb => h1 (Or.inr hb)
              exact countSlopeChanges_expandAffineRepeatAux_mixed (by simp)
                (fun u hu => by cases hu with | head => rfl | tail _ h => cases h) a b hne0 0 hge2
        | shift c da db =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          obtain ⟨tc, hgc, hsc⟩ := hacc c hwf_r; rw [hgc]
          cases tc with
          | empty => simp only [SlopeTagSpec] at hsc ⊢; rw [hsc]; rfl
          | uniform s =>
            simp only [SlopeTagSpec] at hsc ⊢
            refine ⟨fun h => hsc.1 (by cases he : expandRule rules c with | nil => rfl | cons _ _ => rw [he] at h; simp [shiftSegs] at h), ?_⟩
            intro seg hm; rcases mem_shiftSegs_iff.mp hm with ⟨t, ht, rfl⟩; simp [hsc.2 t ht]
          | mixed => simp only [SlopeTagSpec] at hsc ⊢; rw [countSlopeChanges_shiftSegs]; exact hsc
        | «repeat» c reps =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          by_cases h0 : reps = 0
          · subst h0; simp [SlopeTagSpec, expandAffineRepeatAux]
          · simp only [h0, ↓reduceIte]
            obtain ⟨tc, hgc, hsc⟩ := hacc c hwf_r; rw [hgc]
            cases tc with
            | empty => simp only [SlopeTagSpec] at hsc ⊢; rw [hsc, expandAffineRepeatAux_nil]
            | uniform s =>
              simp only [SlopeTagSpec] at hsc ⊢
              exact ⟨expandAffineRepeatAux_ne_nil hsc.1 0 0 0 (by omega),
                     all_slope_expandAffineRepeatAux_zero hsc.2 0 0 reps⟩
            | mixed =>
              simp only [SlopeTagSpec] at hsc ⊢
              exact Nat.le_trans hsc (countSlopeChanges_expandAffineRepeatAux_ge 0 0 0 (by omega))
        | affineRepeat c a b reps =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          by_cases h0 : reps = 0
          · subst h0; simp [SlopeTagSpec, expandAffineRepeatAux]
          · simp only [h0, ↓reduceIte]
            obtain ⟨tc, hgc, hsc⟩ := hacc c hwf_r; rw [hgc]
            cases tc with
            | empty => simp only [SlopeTagSpec] at hsc ⊢; rw [hsc, expandAffineRepeatAux_nil]
            | uniform s =>
              simp only [SlopeTagSpec] at hsc ⊢
              by_cases h1 : reps = 1 ∨ b = 0
              · simp only [h1, ↓reduceIte]
                refine ⟨expandAffineRepeatAux_ne_nil hsc.1 a b 0 (by omega), fun seg hm => ?_⟩
                rcases h1 with rfl | rfl
                · simp only [expandAffineRepeatAux, Int.natCast_zero, Int.zero_mul, shiftSegs_zero, List.append_nil] at hm
                  exact hsc.2 seg hm
                · exact all_slope_expandAffineRepeatAux_zero hsc.2 a 0 reps seg hm
              · simp only [h1, ↓reduceIte]
                have hge2 : 2 ≤ reps := by omega
                have hne0 : b ≠ 0 := fun hb => h1 (Or.inr hb)
                exact countSlopeChanges_expandAffineRepeatAux_mixed hsc.1 hsc.2 a b hne0 0 hge2
            | mixed =>
              simp only [SlopeTagSpec] at hsc ⊢
              exact Nat.le_trans hsc (countSlopeChanges_expandAffineRepeatAux_ge a b 0 (by omega))
        | cat l r' =>
          dsimp only [computeRuleTag]; simp only [SegRule.wf] at hwf_r
          obtain ⟨tl, hgl, hsl⟩ := hacc l hwf_r.1
          obtain ⟨tr, hgr, hsr⟩ := hacc r' hwf_r.2
          rw [hgl, hgr]; exact combineTag_spec hsl hsr
      unfold buildTagsAux
      apply ih (pref ++ [r]) (acc ++ [computeRuleTag acc r]) (by simp [List.append_assoc, heq]) (by simp [hlen])
      intro i hi
      by_cases hlt : i < pref.length
      · rw [List.getElem?_append_left (by omega)]; exact hacc i hlt
      · have heqi : i = pref.length := by simp at hi; omega
        subst heqi; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        exact ⟨computeRuleTag acc r, by simp, htag_r⟩
  refine ⟨by unfold buildTags; rw [buildTagsAux_length]; simp, fun i hi => ?_⟩
  exact hgen rules [] [] rfl rfl (fun _ h => by simp at h) i hi

-- Helper: `splitSegsByX` and `sliceSegsX` preserve uniform slope!
theorem all_slope_splitSegsByX {l : List Seg} {sl : Int} (hall : ∀ s ∈ l, s.logSlope = sl) (xCut : DyadPos) :
    (∀ s ∈ (splitSegsByX l xCut).1, s.logSlope = sl) ∧ (∀ s ∈ (splitSegsByX l xCut).2, s.logSlope = sl) := by
  induction l generalizing xCut with
  | nil => simp [splitSegsByX]
  | cons a rest ih =>
    have ha := hall a (List.Mem.head _)
    have hrest : ∀ s ∈ rest, s.logSlope = sl := fun s hs => hall s (List.Mem.tail _ hs)
    unfold splitSegsByX
    cases xCut.cmp a.dx with
    | lt =>
      constructor
      · intro s hs; cases hs with | head => exact ha | tail _ h => cases h
      · intro s hs; cases hs with | head => exact ha | tail _ h => exact hrest s h
    | eq =>
      constructor
      · intro s hs; cases hs with | head => exact ha | tail _ h => cases h
      · exact hrest
    | gt =>
      have hrec := ih hrest (xCut.sub a.dx)
      exact ⟨fun s hs => by cases hs with | head => exact ha | tail _ h => exact hrec.1 s h, hrec.2⟩

theorem all_slope_sliceSegsX_of_le {l : List Seg} {w : DyadPos} {sl : Int}
    (hw : segsOptWidth l = some w) (hall : ∀ s ∈ l, s.logSlope = sl)
    (xLo : Option DyadPos) (xLen : DyadPos) (hle : (optAddRight xLo xLen).cmp w ≠ .gt) :
    ∀ s ∈ sliceSegsX l xLo xLen, s.logSlope = sl := by
  cases xLo with
  | none =>
    simp only [sliceSegsX, optAddRight] at hle ⊢
    rw [cutPrefixByX_of_le hw hle]; exact (all_slope_splitSegsByX hall xLen).1
  | some lo =>
    simp only [sliceSegsX, optAddRight] at hle ⊢
    have hlt_lo : lo.cmp w = .lt := DyadPos.cmp_lt_le_trans (DyadPos.cmp_lt_add_right lo xLen) hle
    have hw2 := (segsOptWidth_splitSegsByX l lo w hw).2.1 hlt_lo
    have hle_rem : xLen.cmp (w.sub lo) ≠ .gt := by
      have hs : lo.add (w.sub lo) = w := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
      rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hle
    rw [cutPrefixByX_of_le hw2 hle_rem]
    exact (all_slope_splitSegsByX (all_slope_splitSegsByX hall lo).2 xLen).1

-- Unified `sliceSegsX` decomposition for `expandAffineRepeatAux` (powers `.geomRun`, `.repeat`, AND `.affineRepeat`!):
theorem sliceSegsX_expandAffineRepeatAux_decomp (base : List Seg) (a b : Int) (reps : Nat)
    (wc wTot : DyadPos) (hwc : segsOptWidth base = some wc) (hreps : 1 ≤ reps)
    (hwtot : geomSumSpec wc a reps = some wTot)
    (xLo : Option DyadPos) (xLen : DyadPos) (hle : (optAddRight xLo xLen).cmp wTot ≠ .gt) :
    let xEnd := optAddRight xLo xLen
    let res := findGeomCopy wc wc a 0 reps xEnd none
    let kEnd := res.1
    let xRemEnd := res.2.1
    kEnd < reps ∧
    xRemEnd.cmp (wc.scale ((kEnd : Int) * a)) ≠ .gt ∧
    (xLen.cmp xRemEnd = .lt →
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) (some (xRemEnd.sub xLen)) xLen) ∧
    (xLen.cmp xRemEnd = .eq →
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xLen) ∧
    (xLen.cmp xRemEnd = .gt →
      1 ≤ kEnd ∧
      let kPrev := kEnd - 1
      let wPrev := wc.scale ((kPrev : Int) * a)
      let xBefore := xLen.sub xRemEnd
      (xBefore.cmp wPrev = .lt →
        sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
        sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) (some (wPrev.sub xBefore)) xBefore ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd) ∧
      (xBefore.cmp wPrev = .eq →
        sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
        sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) none wPrev ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd) ∧
      (xBefore.cmp wPrev = .gt →
        (splitSegsByX (sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen) (xBefore.sub wPrev)).2 =
        shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd)) := by
  let xEnd := optAddRight xLo xLen
  have hfind := liftCopyAux_sound wc wc a 0 reps (log2Nat reps + 1) 0 xEnd none (by omega)
    (fun d hd => by
      have hmin : min (reps - 0) (2 ^ (log2Nat reps + 1)) = reps := by have := pow2_log2Nat_succ_gt reps; omega
      rw [hmin, Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero, hwtot] at hd
      injection hd with hd'; subst hd'; exact hle)
  have hinv := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 xEnd none
  dsimp only [findGeomCopy] at hfind hinv ⊢
  generalize hres : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 xEnd none = res at hfind hinv ⊢
  rcases res with ⟨kEnd, xRemEnd, yAcc'⟩; dsimp only at hfind hinv ⊢
  have hk_lt : kEnd < reps := hfind.1
  have hrem_le : xRemEnd.cmp (wc.scale ((kEnd : Int) * a)) ≠ .gt := hfind.2.1
  have hL_split : expandAffineRepeatAux base a b 0 reps =
      expandAffineRepeatAux base a b 0 kEnd ++
      (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base ++
       expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1)) := by
    conv => lhs; rw [show reps = kEnd + (1 + (reps - kEnd - 1)) by omega,
                     expandAffineRepeatAux_split, expandAffineRepeatAux_split]
    simp [expandAffineRepeatAux]
  -- Helper: `sliceSegsX` on `L_pref ++ (copy_kEnd ++ L_suf)` when `xEnd = W_pref + xRemEnd`:
  have hwkEnd : segsOptWidth (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) = some (wc.scale ((kEnd : Int) * a)) := by
    rw [segsOptWidth_shiftSegs, hwc]; rfl
  -- First strip the trailing `L_suf` using `sliceSegsX_append_cases`:
  have hstrip_suf : ∀ (uLo : Option DyadPos) (uLen : DyadPos),
      (optAddRight uLo uLen).cmp (wc.scale ((kEnd : Int) * a)) ≠ .gt →
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base ++ expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1)) uLo uLen =
      sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) uLo uLen := by
    intro uLo uLen hule
    have ha := sliceSegsX_append_cases (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base)
      (expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1)) (wc.scale ((kEnd : Int) * a)) hwkEnd uLo uLen
    cases hc : (optAddRight uLo uLen).cmp (wc.scale ((kEnd : Int) * a)) with
    | gt => exact absurd hc hule
    | lt | eq => rw [hc] at ha; exact ha
  refine ⟨hk_lt, hrem_le, ?_, ?_, ?_⟩
  · -- Case 1: `xLen < xRemEnd`
    intro hlt
    rw [hL_split]
    cases hk0 : kEnd with
    | zero =>
      subst hk0
      simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      simp only [expandAffineRepeatAux, List.nil_append]
      have hlo_eq : xLo = some (xRemEnd.sub xLen) := by
        cases xLo with
        | none =>
          simp only [xEnd, optAddRight] at hinv; rw [hinv, DyadPos.cmp_self_eq] at hlt; cases hlt
        | some lo =>
          simp only [xEnd, optAddRight] at hinv
          congr 1; rw [hinv, DyadPos.add_comm lo xLen, DyadPos.add_sub_left]
      rw [hlo_eq]; apply hstrip_suf
      simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt)]; exact hrem_le
    | succ m =>
      subst hk0
      obtain ⟨wPref, hwPref⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
      rw [hwPref] at hinv; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      have hwp_eq : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some wPref := by
        rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPref]
        simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
      have hEnd_gt : xEnd.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRemEnd
      have hlo_some : ∃ lo, xLo = some lo ∧ lo = wPref.add (xRemEnd.sub xLen) := by
        cases xLo with
        | none =>
          exfalso; simp only [xEnd, optAddRight] at hinv
          have hlt1 : xRemEnd.cmp xLen = .lt := by
            rw [← hinv, DyadPos.add_comm]; exact DyadPos.cmp_lt_add_right xRemEnd wPref
          rw [DyadPos.cmp_flip_lt_gt hlt] at hlt1; cases hlt1
        | some lo =>
          refine ⟨lo, rfl, ?_⟩
          simp only [xEnd, optAddRight] at hinv
          have hsub : xRemEnd = (xRemEnd.sub xLen).add xLen := (DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt)).symm
          rw [hsub, ← DyadPos.add_assoc] at hinv
          rw [DyadPos.add_comm lo xLen, DyadPos.add_comm (wPref.add (xRemEnd.sub xLen)) xLen] at hinv
          exact (DyadPos.add_left_cancel hinv).symm
      rcases hlo_some with ⟨lo, rfl, hlo_eq⟩
      have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
        (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base ++ expandAffineRepeatAux base a b (m + 1 + 1) (reps - (m + 1) - 1))
        wPref hwp_eq (some lo) xLen
      have hgt_lo : lo.cmp wPref = .gt := by rw [hlo_eq]; exact DyadPos.cmp_gt_add_left wPref _
      have hsub_lo : lo.sub wPref = xRemEnd.sub xLen := by rw [hlo_eq]; exact DyadPos.add_sub_left wPref _
      simp only [optAddRight] at ha
      have hEnd' : (lo.add xLen).cmp wPref = .gt := hEnd_gt
      rw [hEnd', hgt_lo, hsub_lo] at ha; rw [ha]
      apply hstrip_suf; simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt)]; exact hrem_le
  · -- Case 2: `xLen = xRemEnd`
    intro heq
    have hx_eq : xLen = xRemEnd := (DyadPos.cmp_eq_iff _ _).mp heq
    rw [hL_split]
    cases hk0 : kEnd with
    | zero =>
      subst hk0; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      simp only [expandAffineRepeatAux, List.nil_append]
      have hlo_none : xLo = none := by
        cases xLo with
        | none => rfl
        | some lo =>
          exfalso; simp only [xEnd, optAddRight, hx_eq] at hinv
          have hlt := DyadPos.cmp_lt_add_right xRemEnd lo
          rw [DyadPos.add_comm, ← hinv, DyadPos.cmp_self_eq] at hlt; cases hlt
      rw [hlo_none]; apply hstrip_suf; simp only [optAddRight, hx_eq]; exact hrem_le
    | succ m =>
      subst hk0
      obtain ⟨wPref, hwPref⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
      rw [hwPref] at hinv; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
      have hwp_eq : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some wPref := by
        rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPref]
        simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
      have hEnd_gt : xEnd.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRemEnd
      have hlo_some : xLo = some wPref := by
        cases xLo with
        | none =>
          exfalso; simp only [xEnd, optAddRight, hx_eq] at hinv
          have hlt := DyadPos.cmp_lt_add_right xRemEnd wPref
          rw [DyadPos.add_comm xRemEnd wPref, hinv, DyadPos.cmp_self_eq] at hlt; cases hlt
        | some lo =>
          simp only [xEnd, optAddRight, hx_eq] at hinv
          rw [DyadPos.add_comm lo xRemEnd, DyadPos.add_comm wPref xRemEnd] at hinv
          rw [DyadPos.add_left_cancel hinv]
      rw [hlo_some]
      have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
        (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base ++ expandAffineRepeatAux base a b (m + 1 + 1) (reps - (m + 1) - 1))
        wPref hwp_eq (some wPref) xLen
      have hEnd' : (optAddRight (some wPref) xLen).cmp wPref = .gt := by
        simp only [optAddRight]; exact DyadPos.cmp_gt_add_left wPref xLen
      rw [hEnd'] at ha; dsimp only at ha; rw [DyadPos.cmp_self_eq] at ha; rw [ha]
      apply hstrip_suf; simp only [optAddRight, hx_eq]; exact hrem_le
  · -- Case 3: `xLen > xRemEnd`
    intro hgt
    have hk_pos : 1 ≤ kEnd := by
      cases hk0 : kEnd with
      | succ _ => omega
      | zero =>
        exfalso; subst hk0; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
        cases xLo with
        | none => simp only [xEnd, optAddRight] at hinv; rw [hinv, DyadPos.cmp_self_eq] at hgt; cases hgt
        | some lo =>
          simp only [xEnd, optAddRight] at hinv
          have hlt := DyadPos.cmp_lt_add_right xLen lo
          rw [DyadPos.add_comm xLen lo, ← hinv, hgt] at hlt; cases hlt
    refine ⟨hk_pos, ?_⟩
    let kPrev := kEnd - 1
    let wPrev := wc.scale ((kPrev : Int) * a)
    let xBefore := xLen.sub xRemEnd
    obtain ⟨wPref, hwPref⟩ := geomSumSpec_some_of_pos wc a hk_pos
    rw [hwPref] at hinv; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv
    have hwp_eq : segsOptWidth (expandAffineRepeatAux base a b 0 kEnd) = some wPref := by
      rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPref]
      simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
    have hEnd_gt : xEnd.cmp wPref = .gt := by rw [← hinv]; exact DyadPos.cmp_gt_add_left wPref xRemEnd
    have hsub_end : xEnd.sub wPref = xRemEnd := by rw [← hinv]; exact DyadPos.add_sub_left wPref xRemEnd
    -- First split `expandAffineRepeatAux base a b 0 reps` at `wPref`!
    have hlo_lt_pref : match xLo with
        | none => xLen = wPref.add xRemEnd ∧ xBefore = wPref
        | some lo => lo.cmp wPref = .lt ∧ wPref.sub lo = xBefore := by
      cases xLo with
      | none =>
        simp only [xEnd, optAddRight] at hinv
        refine ⟨hinv.symm, ?_⟩
        dsimp only [xBefore]; rw [← hinv, DyadPos.add_comm, DyadPos.add_sub_left]
      | some lo =>
        simp only [xEnd, optAddRight] at hinv
        have hxsum : xBefore.add xRemEnd = xLen := DyadPos.sub_add_cancel hgt
        have hlo_add : lo.add xBefore = wPref := by
          apply DyadPos.add_left_cancel (a := xRemEnd)
          rw [DyadPos.add_comm xRemEnd (lo.add xBefore), DyadPos.add_assoc, hxsum, DyadPos.add_comm xRemEnd wPref, hinv]
        refine ⟨by rw [← hlo_add]; exact DyadPos.cmp_lt_add_right lo xBefore,
                by rw [← hlo_add]; exact DyadPos.add_sub_left lo xBefore⟩
    have hsplit_kEnd : sliceSegsX (expandAffineRepeatAux base a b 0 reps) xLo xLen =
        sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore ++
        sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd := by
      rw [hL_split]
      have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 kEnd)
        (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base ++ expandAffineRepeatAux base a b (kEnd + 1) (reps - kEnd - 1))
        wPref hwp_eq xLo xLen
      rw [hEnd_gt] at ha; dsimp only at ha
      cases xLo with
      | none =>
        dsimp only [xEnd, optAddRight] at ha hlo_lt_pref hsub_end
        rw [ha, hsub_end, hstrip_suf none xRemEnd hrem_le, hlo_lt_pref.2, sliceSegsX_full hwp_eq]
      | some lo =>
        dsimp only [xEnd, optAddRight] at ha hlo_lt_pref hsub_end
        rw [hlo_lt_pref.1] at ha; dsimp only at ha
        rw [ha, hlo_lt_pref.2, hsub_end, hstrip_suf none xRemEnd hrem_le]
    -- Also rewrite `expandAffineRepeatAux base a b 0 kEnd = expandAffineRepeatAux base a b 0 kPrev ++ copy_kPrev`!
    have hpref_split : expandAffineRepeatAux base a b 0 kEnd =
        expandAffineRepeatAux base a b 0 kPrev ++ shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base := by
      conv => lhs; rw [show kEnd = kPrev + 1 by omega, expandAffineRepeatAux_split]
      simp [expandAffineRepeatAux]
    have hwkPrev : segsOptWidth (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) = some wPrev := by
      rw [segsOptWidth_shiftSegs, hwc]; rfl
    -- Now compare `xBefore` vs `wPrev`!
    have hpref_end : optAddRight xLo xBefore = wPref := by
      cases xLo with
      | none => exact hlo_lt_pref.2
      | some lo =>
        simp only [optAddRight]; rw [← hlo_lt_pref.2, DyadPos.add_comm]
        exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo_lt_pref.1)
    have hpref_cases :
        (xBefore.cmp wPrev = .lt →
          sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore =
          sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) (some (wPrev.sub xBefore)) xBefore) ∧
        (xBefore.cmp wPrev = .eq →
          sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore =
          sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) none wPrev) ∧
        (xBefore.cmp wPrev = .gt →
          (splitSegsByX (sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore) (xBefore.sub wPrev)).2 =
          shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) base) := by
      rw [hpref_split]
      cases hkp0 : kPrev with
      | zero =>
        simp only [expandAffineRepeatAux, List.nil_append]
        have hw_eq : wPref = wPrev := by
          rw [hpref_split] at hwp_eq; rw [hkp0] at hwp_eq; simp only [expandAffineRepeatAux, List.nil_append] at hwp_eq
          have hwk0 : segsOptWidth (shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) base) = some wPrev := by
            rw [← hkp0]; exact hwkPrev
          rw [hwk0] at hwp_eq; injection hwp_eq with hEq; exact hEq.symm
        refine ⟨fun hlt_b => ?_, fun heq_b => ?_, fun hgt_b => ?_⟩
        · cases xLo with
          | none => simp only [optAddRight] at hpref_end; rw [hpref_end, hw_eq, DyadPos.cmp_self_eq] at hlt_b; cases hlt_b
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlo_w : lo = wPrev.sub xBefore := by
              rw [← hw_eq, ← hpref_end, DyadPos.add_comm, DyadPos.add_sub_left]
            rw [hlo_w]
        · have hx_eq := (DyadPos.cmp_eq_iff _ _).mp heq_b
          cases xLo with
          | none => rw [hx_eq]
          | some lo =>
            exfalso; simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right xBefore lo
            rw [DyadPos.add_comm, hpref_end, hw_eq, hx_eq, DyadPos.cmp_self_eq] at hlt; cases hlt
        · exfalso
          cases xLo with
          | none => simp only [optAddRight] at hpref_end; rw [hpref_end, hw_eq, DyadPos.cmp_self_eq] at hgt_b; cases hgt_b
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right xBefore lo
            rw [DyadPos.add_comm xBefore lo, hpref_end, hw_eq, hgt_b] at hlt; cases hlt
      | succ m =>
        obtain ⟨wPP, hwPP⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
        have hwPP_eq : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some wPP := by
          rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwPP]
          simp only [Int.natCast_zero, Int.zero_mul, optScalePos, DyadPos.scale_zero]
        have hwkM : segsOptWidth (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base) = some wPrev := by
          rw [← hkp0]; exact hwkPrev
        have hw_sum : wPP.add wPrev = wPref := by
          rw [hpref_split] at hwp_eq
          have h1 : expandAffineRepeatAux base a b 0 kPrev = expandAffineRepeatAux base a b 0 (m + 1) := by rw [hkp0]
          rw [h1, segsOptWidth_append, hwPP_eq, hwkPrev] at hwp_eq
          simp only [optAddPos, Option.some.injEq] at hwp_eq; exact hwp_eq
        have hEnd_gtPP : (optAddRight xLo xBefore).cmp wPP = .gt := by
          rw [hpref_end, ← hw_sum]; exact DyadPos.cmp_gt_add_left wPP wPrev
        have ha := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
          (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base) wPP hwPP_eq xLo xBefore
        rw [hEnd_gtPP] at ha; dsimp only at ha
        refine ⟨fun hlt_b => ?_, fun heq_b => ?_, fun hgt_b => ?_⟩
        · cases xLo with
          | none =>
            exfalso; simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right wPrev wPP
            rw [DyadPos.add_comm, hw_sum, ← hpref_end, DyadPos.cmp_flip_lt_gt hlt_b] at hlt; cases hlt
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlo_eq : lo = wPP.add (wPrev.sub xBefore) := by
              apply DyadPos.add_left_cancel (a := xBefore)
              rw [DyadPos.add_comm xBefore lo, hpref_end, ← hw_sum,
                  DyadPos.add_comm xBefore (wPP.add (wPrev.sub xBefore)), DyadPos.add_assoc,
                  DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_b)]
            have hgt_lo : lo.cmp wPP = .gt := by rw [hlo_eq]; exact DyadPos.cmp_gt_add_left wPP _
            dsimp only at ha; rw [hgt_lo] at ha; dsimp only at ha; rw [ha, hlo_eq, DyadPos.add_sub_left]
        · have hx_eq := (DyadPos.cmp_eq_iff _ _).mp heq_b
          cases xLo with
          | none =>
            exfalso; simp only [optAddRight] at hpref_end
            have hlt := DyadPos.cmp_lt_add_right wPrev wPP
            rw [DyadPos.add_comm, hw_sum, ← hpref_end, hx_eq, DyadPos.cmp_self_eq] at hlt; cases hlt
          | some lo =>
            simp only [optAddRight] at hpref_end
            have hlo_eq : lo = wPP := by
              apply DyadPos.add_left_cancel (a := wPrev)
              rw [DyadPos.add_comm wPrev lo, ← hx_eq, hpref_end, hx_eq, DyadPos.add_comm wPrev wPP, hw_sum]
            dsimp only at ha; rw [hlo_eq, DyadPos.cmp_self_eq] at ha; dsimp only at ha; rw [hlo_eq, ha, hx_eq]
        · have hsp_add := splitSegsByX_sliceSegsX_add
            (expandAffineRepeatAux base a b 0 (m + 1) ++ shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base)
            xLo (xBefore.sub wPrev) wPrev
          rw [DyadPos.sub_add_cancel hgt_b] at hsp_add
          rw [hsp_add]; dsimp only
          have hlo2 : optAddPos xLo (some (xBefore.sub wPrev)) = some wPP := by
            cases xLo with
            | none =>
              simp only [optAddPos, optAddRight] at hpref_end ⊢
              congr 1; apply DyadPos.add_left_cancel (a := wPrev)
              rw [DyadPos.add_comm wPrev (xBefore.sub wPrev), DyadPos.sub_add_cancel hgt_b, hpref_end, DyadPos.add_comm, hw_sum]
            | some lo =>
              simp only [optAddPos, optAddRight] at hpref_end ⊢
              congr 1; apply DyadPos.add_left_cancel (a := wPrev)
              rw [DyadPos.add_comm wPrev (lo.add (xBefore.sub wPrev)), DyadPos.add_assoc,
                  DyadPos.sub_add_cancel hgt_b, hpref_end, DyadPos.add_comm, hw_sum]
          rw [hlo2]
          have ha2 := sliceSegsX_append_cases (expandAffineRepeatAux base a b 0 (m + 1))
            (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) base) wPP hwPP_eq (some wPP) wPrev
          simp only [optAddRight, DyadPos.cmp_gt_add_left, DyadPos.cmp_self_eq] at ha2
          rw [ha2, sliceSegsX_full hwkM]
    refine ⟨fun hlt_b => ?_, fun heq_b => ?_, fun hgt_b => ?_⟩
    · rw [hsplit_kEnd]; exact congrArg (· ++ _) (hpref_cases.1 hlt_b)
    · rw [hsplit_kEnd]; exact congrArg (· ++ _) (hpref_cases.2.1 heq_b)
    · rw [hsplit_kEnd]
      have hxb_lt : (xBefore.sub wPrev).cmp xBefore = .lt := by
        have hlt := DyadPos.cmp_lt_add_right (xBefore.sub wPrev) wPrev
        rwa [DyadPos.sub_add_cancel hgt_b] at hlt
      have happ := splitSegsByX_append (sliceSegsX (expandAffineRepeatAux base a b 0 kEnd) xLo xBefore)
        (sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) base) none xRemEnd) (xBefore.sub wPrev)
      rw [segsOptWidth_sliceSegsX] at happ; dsimp only at happ; rw [hxb_lt] at happ
      rw [happ]; dsimp only
      exact congrArg (· ++ _) (hpref_cases.2.2 hgt_b)

def queryConstSlopeRule (rules : List SegRule) (spans : List SegSpan) (tags : List SlopeTag) :
    Nat → Nat → Int → Int → Option DyadPos → DyadPos → Option Int
  | 0, _, _, _, _, _ => none
  | fuel + 1, idx, da, db, xLo, xLen =>
    match tags[idx]? with
    | some (.uniform s) => some (s + db)
    | some .empty | none => none
    | some .mixed =>
      match spans[idx]? with
      | some (some wIdx, _) =>
        if xLo.isNone && xLen == wIdx.scale da then none
        else
          match rules[idx]? with
          | some (.shift c da' db') =>
            queryConstSlopeRule rules spans tags fuel c (da + da') (db + db') xLo xLen
          | some (.geomRun dx0 a s0 b len) =>
            if len = 0 then none
            else
              let xEnd := optAddRight xLo xLen
              let w0 := dx0.scale da
              let (kEnd, xRemEnd, _) := findGeomCopy w0 w0 a 0 len xEnd none
              match xLen.cmp xRemEnd with
              | .gt => none
              | _   => some (s0 + db + (kEnd : Int) * b)
          | some (.repeat c reps) =>
            if reps = 0 then none
            else
              match spans[c]? with
              | some (some wc, _) =>
                let wc' := wc.scale da
                let xEnd := optAddRight xLo xLen
                let (_, xRemEnd, _) := findGeomCopy wc' wc' 0 0 reps xEnd none
                match xLen.cmp xRemEnd with
                | .lt => queryConstSlopeRule rules spans tags fuel c da db (some (xRemEnd.sub xLen)) xLen
                | .eq => queryConstSlopeRule rules spans tags fuel c da db none xLen
                | .gt =>
                  let xBefore := xLen.sub xRemEnd
                  match xBefore.cmp wc' with
                  | .gt => none
                  | .eq =>
                    match queryConstSlopeRule rules spans tags fuel c da db none wc',
                          queryConstSlopeRule rules spans tags fuel c da db none xRemEnd with
                    | some s1, some s2 => if s1 = s2 then some s1 else none
                    | _, _ => none
                  | .lt =>
                    match queryConstSlopeRule rules spans tags fuel c da db (some (wc'.sub xBefore)) xBefore,
                          queryConstSlopeRule rules spans tags fuel c da db none xRemEnd with
                    | some s1, some s2 => if s1 = s2 then some s1 else none
                    | _, _ => none
              | _ => none
          | some (.affineRepeat c a b reps) =>
            if reps = 0 then none
            else
              match spans[c]? with
              | some (some wc, _) =>
                let wc' := wc.scale da
                let xEnd := optAddRight xLo xLen
                let (kEnd, xRemEnd, _) := findGeomCopy wc' wc' a 0 reps xEnd none
                match xLen.cmp xRemEnd with
                | .lt =>
                  queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b)
                    (some (xRemEnd.sub xLen)) xLen
                | .eq =>
                  queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b)
                    none xLen
                | .gt =>
                  if kEnd = 0 then none
                  else
                    let kPrev := kEnd - 1
                    let wPrev := wc.scale (da + (kPrev : Int) * a)
                    let xBefore := xLen.sub xRemEnd
                    match xBefore.cmp wPrev with
                    | .gt => none
                    | .eq =>
                      match queryConstSlopeRule rules spans tags fuel c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) none wPrev,
                            queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd with
                      | some s1, some s2 => if s1 = s2 then some s1 else none
                      | _, _ => none
                    | .lt =>
                      match queryConstSlopeRule rules spans tags fuel c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (some (wPrev.sub xBefore)) xBefore,
                            queryConstSlopeRule rules spans tags fuel c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd with
                      | some s1, some s2 => if s1 = s2 then some s1 else none
                      | _, _ => none
              | _ => none
          | some (.cat l r) =>
            match spans[l]? with
            | some (none, _) => queryConstSlopeRule rules spans tags fuel r da db xLo xLen
            | some (some wl0, _) =>
              let wl' := wl0.scale da
              let xEnd := optAddRight xLo xLen
              match xEnd.cmp wl' with
              | .lt | .eq => queryConstSlopeRule rules spans tags fuel l da db xLo xLen
              | .gt =>
                match xLo with
                | none =>
                  match queryConstSlopeRule rules spans tags fuel l da db none wl',
                        queryConstSlopeRule rules spans tags fuel r da db none (xEnd.sub wl') with
                  | some s1, some s2 => if s1 = s2 then some s1 else none
                  | _, _ => none
                | some lo =>
                  match lo.cmp wl' with
                  | .gt => queryConstSlopeRule rules spans tags fuel r da db (some (lo.sub wl')) xLen
                  | .eq => queryConstSlopeRule rules spans tags fuel r da db none xLen
                  | .lt =>
                    match queryConstSlopeRule rules spans tags fuel l da db (some lo) (wl'.sub lo),
                          queryConstSlopeRule rules spans tags fuel r da db none (xEnd.sub wl') with
                    | some s1, some s2 => if s1 = s2 then some s1 else none
                    | _, _ => none
            | none => none
          | _ => none
      | _ => none

def queryConstSlopeGlobal (G : SegSLP) (spans : List SegSpan) (tags : List SlopeTag)
    (xLo : Option DyadPos) (xLen : DyadPos) : Option Int :=
  match spans[G.root]? with
  | some (some w1, _) =>
    let xEnd := optAddRight xLo xLen
    match xEnd.cmp w1 with
    | .lt | .eq => queryConstSlopeRule G.rules spans tags (G.root + 1) G.root 0 0 xLo xLen
    | .gt =>
      match xLo with
      | none =>
        match queryConstSlopeRule G.rules spans tags (G.root + 1) G.root 0 0 none w1 with
        | some 0 => some 0
        | _ => none
      | some lo =>
        match lo.cmp w1 with
        | .gt | .eq => some 0
        | .lt =>
          match queryConstSlopeRule G.rules spans tags (G.root + 1) G.root 0 0 (some lo) (w1.sub lo) with
          | some 0 => some 0
          | _ => none
  | _ => some 0

theorem merge_query_spec {q1 q2 : Option Int} {s1 s2 : List Seg}
    (hne1 : s1 ≠ []) (hne2 : s2 ≠ [])
    (hq1 : (∀ sl, q1 = some sl → ∀ seg ∈ s1, seg.logSlope = sl) ∧ (q1 = none → 1 ≤ countSlopeChanges s1))
    (hq2 : (∀ sl, q2 = some sl → ∀ seg ∈ s2, seg.logSlope = sl) ∧ (q2 = none → 1 ≤ countSlopeChanges s2)) :
    let q := match q1, q2 with | some a, some b => if a = b then some a else none | _, _ => none
    (∀ sl, q = some sl → ∀ seg ∈ s1 ++ s2, seg.logSlope = sl) ∧
    (q = none → 1 ≤ countSlopeChanges (s1 ++ s2)) := by
  cases q1 with
  | none =>
    refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
    have h1 := hq1.2 rfl; have ha := countSlopeChanges_append s1 s2; omega
  | some a =>
    cases q2 with
    | none =>
      refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
      have h2 := hq2.2 rfl; have ha := countSlopeChanges_append s1 s2; omega
    | some b =>
      dsimp only
      by_cases he : a = b
      · subst he; simp only [↓reduceIte]
        refine ⟨fun sl hsl seg hm => ?_, fun h => by cases h⟩
        injection hsl with hEq; subst hEq
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hq1.1 a rfl seg hm1
        · exact hq2.1 a rfl seg hm2
      · simp only [he, ↓reduceIte]
        refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
        cases s1 with
        | nil => exact absurd rfl hne1
        | cons u us =>
          cases s2 with
          | nil => exact absurd rfl hne2
          | cons v vs =>
            apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
              (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
            rw [hq1.1 a rfl u (List.Mem.head _), hq2.1 b rfl v (List.Mem.head _)]; exact he

theorem queryConstSlopeRule_spec (rules : List SegRule) (hwf : SegRulesWF rules) :
    ∀ (fuel idx : Nat) (da db : Int) (xLo : Option DyadPos) (xLen w : DyadPos),
      idx < rules.length → idx < fuel →
      segsOptWidth (expandRule rules idx) = some w →
      (optAddRight xLo xLen).cmp (w.scale da) ≠ .gt →
      let q := queryConstSlopeRule rules (buildSpans rules) (buildTags rules) fuel idx da db xLo xLen
      let S := sliceSegsX (shiftSegs da db (expandRule rules idx)) xLo xLen
      (∀ s, q = some s → ∀ seg ∈ S, seg.logSlope = s) ∧
      (q = none → 1 ≤ countSlopeChanges S) := by
  have hsp := buildSpans_sound rules hwf
  have htg := buildTags_sound rules hwf
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro idx da db xLo xLen w hi hf hw hle
    obtain ⟨t, hgt, hst⟩ := htg.2 idx hi
    unfold queryConstSlopeRule; rw [hgt]
    have hw_sh : segsOptWidth (shiftSegs da db (expandRule rules idx)) = some (w.scale da) := by
      rw [segsOptWidth_shiftSegs, hw]; rfl
    cases t with
    | empty =>
      simp only [SlopeTagSpec] at hst; rw [hst] at hw; cases hw
    | uniform s0 =>
      simp only [SlopeTagSpec] at hst
      refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
      injection hs with hEq; subst hEq
      have hall : ∀ u ∈ shiftSegs da db (expandRule rules idx), u.logSlope = s0 + db := fun u hu => by
        rcases mem_shiftSegs_iff.mp hu with ⟨v, hv, rfl⟩; simp [hst.2 v hv]
      exact all_slope_sliceSegsX_of_le hw_sh hall xLo xLen hle seg hm
    | mixed =>
      simp only [SlopeTagSpec] at hst
      rw [hsp.2 idx hi, hw]; dsimp only
      by_cases hfull : xLo.isNone && xLen == w.scale da
      · simp only [hfull, ↓reduceIte]
        have hlo_n : xLo = none := by cases xLo <;> simp at hfull ⊢
        have hlen_w : xLen = w.scale da := by
          have h2 : (xLen == w.scale da) = true := by rw [hlo_n] at hfull; simpa using hfull
          exact eq_of_beq h2
        subst hlo_n; subst hlen_w
        refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
        rw [sliceSegsX_full hw_sh, countSlopeChanges_shiftSegs]; exact hst
      · simp only [hfull]
        rw [List.getElem?_eq_getElem hi]
        have hrwf := hwf idx hi
        have hexp := expandRule_eq_of_wf hwf hi
        cases hr : rules[idx]'hi with
        | empty => rw [hr] at hexp; rw [hexp] at hw; cases hw
        | single s => rw [hr] at hexp; rw [hexp] at hst; simp [countSlopeChanges, countSlopeChangesAux] at hst
        | shift c da' db' =>
          rw [hr] at hrwf hexp; simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [segsOptWidth_shiftSegs] at hw
          cases hwc : segsOptWidth (expandRule rules c) with
          | none => rw [hwc] at hw; cases hw
          | some wc =>
            rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
            rw [DyadPos.scale_add_exp] at hle
            have hle' : (optAddRight xLo xLen).cmp (wc.scale (da + da')) ≠ .gt := by
              rwa [show da + da' = da' + da by omega]
            rw [shiftSegs_comp]
            exact ih c (da + da') (db + db') xLo xLen wc (by omega) (by omega) hwc hle'
        | geomRun dx0 a s0 b len =>
          rw [hr] at hexp; dsimp only at hexp ⊢; rw [hexp] at hw hst ⊢
          have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
          simp only [hlen_ne, ↓reduceIte]
          rw [expandGeomRunAux_eq_affineRepeat] at hw hst ⊢
          rw [shiftSegs_expandAffineRepeatAux]
          have hb_ne : b ≠ 0 := by
            intro hb0; subst hb0
            have h1 : ∀ u ∈ ([⟨dx0, s0⟩] : List Seg), u.logSlope = s0 := fun u hu => by
              cases hu with | head => rfl | tail _ h => cases h
            have hz := countSlopeChanges_of_all_eq (all_slope_expandAffineRepeatAux_zero h1 a 0 len)
            omega
          have hwtot : geomSumSpec (dx0.scale da) a len = some (w.scale da) := by
            rw [segsOptWidth_expandAffineRepeatAux] at hw
            simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
            rw [geomSumSpec_scale]
            cases hg : geomSumSpec dx0 a len with
            | none => rw [hg] at hw; cases hw
            | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
          have hdec := sliceSegsX_expandAffineRepeatAux_decomp (shiftSegs da db [⟨dx0, s0⟩]) a b len
            (dx0.scale da) (w.scale da) rfl (by omega) hwtot xLo xLen hle
          dsimp only at hdec ⊢
          generalize hres : findGeomCopy (dx0.scale da) (dx0.scale da) a 0 len (optAddRight xLo xLen) none = res at hdec ⊢
          rcases res with ⟨kEnd, xRemEnd, _⟩; dsimp only at hdec ⊢
          have hall_copy : ∀ k (seg : Seg), seg ∈ shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db [⟨dx0, s0⟩]) →
              seg.logSlope = s0 + db + (k : Int) * b := fun k seg hm => by
            simp only [shiftSegs, List.map_cons, List.map_nil] at hm
            cases hm with | head => rfl | tail _ h => cases h
          have hwk : ∀ k, segsOptWidth (shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) =
              some ((dx0.scale da).scale ((k : Int) * a)) := fun k => by
            simp only [shiftSegs, List.map_cons, List.map_nil, segsOptWidth, optAddPos]
          cases hc : xLen.cmp xRemEnd with
          | lt =>
            rw [hdec.2.2.1 hc]
            refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
            injection hs with hEq; subst hEq
            have hle_sub : (optAddRight (some (xRemEnd.sub xLen)) xLen).cmp ((dx0.scale da).scale ((kEnd : Int) * a)) ≠ .gt := by
              simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)]; exact hdec.2.1
            exact all_slope_sliceSegsX_of_le (hwk kEnd) (hall_copy kEnd) _ _ hle_sub seg hm
          | eq =>
            rw [hdec.2.2.2.1 hc]
            refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
            injection hs with hEq; subst hEq
            have hx_eq := (DyadPos.cmp_eq_iff _ _).mp hc
            exact all_slope_sliceSegsX_of_le (hwk kEnd) (hall_copy kEnd) none xLen (by simp only [optAddRight, hx_eq]; exact hdec.2.1) seg hm
          | gt =>
            refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
            obtain ⟨hk_pos, hgt_c⟩ := hdec.2.2.2.2 hc
            let kPrev := kEnd - 1
            let wPrev := (dx0.scale da).scale ((kPrev : Int) * a)
            let xBefore := xLen.sub xRemEnd
            have hne_end := sliceSegsX_ne_nil (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd
            have hall_end : ∀ seg ∈ sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd,
                seg.logSlope = s0 + db + (kEnd : Int) * b :=
              all_slope_sliceSegsX_of_le (hwk kEnd) (hall_copy kEnd) none xRemEnd hdec.2.1
            have hne_sl : s0 + db + (kPrev : Int) * b ≠ s0 + db + (kEnd : Int) * b := by
              have : (kEnd : Int) * b = (kPrev : Int) * b + b := by
                rw [show kEnd = kPrev + 1 by omega, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
              omega
            cases hcb : xBefore.cmp wPrev with
            | lt =>
              rw [hgt_c.1 hcb]
              have hne_prev := sliceSegsX_ne_nil (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) (some (wPrev.sub xBefore)) xBefore
              have hle_prev : (optAddRight (some (wPrev.sub xBefore)) xBefore).cmp wPrev ≠ .gt := by
                simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcb), DyadPos.cmp_self_eq]; intro c; cases c
              have hall_prev := all_slope_sliceSegsX_of_le (hwk kPrev) (hall_copy kPrev) (some (wPrev.sub xBefore)) xBefore hle_prev
              cases hp1 : sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) (some (wPrev.sub xBefore)) xBefore with
              | nil => exact absurd hp1 hne_prev
              | cons u us =>
                cases hp2 : sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd with
                | nil => exact absurd hp2 hne_end
                | cons v vs =>
                  apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                    (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
                  rw [hall_prev u (by rw [hp1]; exact List.Mem.head _), hall_end v (by rw [hp2]; exact List.Mem.head _)]
                  exact hne_sl
            | eq =>
              rw [hgt_c.2.1 hcb]
              have hne_prev := sliceSegsX_ne_nil (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none wPrev
              have hall_prev := all_slope_sliceSegsX_of_le (hwk kPrev) (hall_copy kPrev) none wPrev
                (by simp only [optAddRight, wPrev, DyadPos.cmp_self_eq]; intro h; cases h)
              cases hp1 : sliceSegsX (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none wPrev with
              | nil => exact absurd hp1 hne_prev
              | cons u us =>
                cases hp2 : sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd with
                | nil => exact absurd hp2 hne_end
                | cons v vs =>
                  apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                    (List.mem_append_left _ (List.Mem.head _)) (List.mem_append_right _ (List.Mem.head _))
                  rw [hall_prev u (by rw [hp1]; exact List.Mem.head _), hall_end v (by rw [hp2]; exact List.Mem.head _)]
                  exact hne_sl
            | gt =>
              have hsp_le := countSlopeChanges_splitSegsByX_le (sliceSegsX (expandAffineRepeatAux (shiftSegs da db [⟨dx0, s0⟩]) a b 0 len) xLo xLen) (xBefore.sub wPrev)
              rw [hgt_c.2.2 hcb] at hsp_le
              cases hp2 : sliceSegsX (shiftSegs ((kEnd : Int) * a) ((kEnd : Int) * b) (shiftSegs da db [⟨dx0, s0⟩])) none xRemEnd with
              | nil => exact absurd hp2 hne_end
              | cons v vs =>
                rw [hp2] at hsp_le
                have hpos : 1 ≤ countSlopeChanges (shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩]) ++ v :: vs) := by
                  let u : Seg := ⟨(dx0.scale da).scale ((kPrev : Int) * a), s0 + db + (kPrev : Int) * b⟩
                  have hu : u ∈ shiftSegs ((kPrev : Int) * a) ((kPrev : Int) * b) (shiftSegs da db [⟨dx0, s0⟩]) := by
                    simp only [shiftSegs, List.map_cons, List.map_nil]; exact List.Mem.head _
                  apply countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                    (List.mem_append_left _ hu) (List.mem_append_right _ (List.Mem.head _))
                  rw [hall_end v (by rw [hp2]; exact List.Mem.head _)]; exact hne_sl
                dsimp only [kPrev] at hpos; omega
        | «repeat» c reps =>
          rw [hr] at hrwf hexp; simp only [SegRule.wf] at hrwf; rw [hexp] at hw hst ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule rules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only; rw [shiftSegs_expandAffineRepeatAux]
            have hwtot : geomSumSpec (wc.scale da) 0 reps = some (w.scale da) := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc 0 reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hw_sh_c : segsOptWidth (shiftSegs da db (expandRule rules c)) = some (wc.scale da) := by
              rw [segsOptWidth_shiftSegs, hwc]; rfl
            have hdec := sliceSegsX_expandAffineRepeatAux_decomp (shiftSegs da db (expandRule rules c)) 0 0 reps
              (wc.scale da) (w.scale da) hw_sh_c (by omega) hwtot xLo xLen hle
            dsimp only at hdec ⊢
            generalize hres : findGeomCopy (wc.scale da) (wc.scale da) 0 0 reps (optAddRight xLo xLen) none = res at hdec ⊢
            rcases res with ⟨kEnd, xRemEnd, _⟩; dsimp only at hdec ⊢
            simp only [Int.mul_zero, DyadPos.scale_zero, shiftSegs_zero] at hdec
            cases hc : xLen.cmp xRemEnd with
            | lt =>
              rw [hdec.2.2.1 hc]
              have hle_sub : (optAddRight (some (xRemEnd.sub xLen)) xLen).cmp (wc.scale da) ≠ .gt := by
                simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)]; exact hdec.2.1
              exact ih c da db (some (xRemEnd.sub xLen)) xLen wc (by omega) (by omega) hwc hle_sub
            | eq =>
              rw [hdec.2.2.2.1 hc]
              have hx_eq := (DyadPos.cmp_eq_iff _ _).mp hc
              exact ih c da db none xLen wc (by omega) (by omega) hwc (by simp only [optAddRight, hx_eq]; exact hdec.2.1)
            | gt =>
              obtain ⟨_, hgt_c⟩ := hdec.2.2.2.2 hc
              let xBefore := xLen.sub xRemEnd
              cases hcb : xBefore.cmp (wc.scale da) with
              | lt =>
                rw [hgt_c.1 hcb]
                have hle1 : (optAddRight (some ((wc.scale da).sub xBefore)) xBefore).cmp (wc.scale da) ≠ .gt := by
                  simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcb), DyadPos.cmp_self_eq]; intro c; cases c
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c da db (some ((wc.scale da).sub xBefore)) xBefore wc (by omega) (by omega) hwc hle1)
                  (ih c da db none xRemEnd wc (by omega) (by omega) hwc hdec.2.1)
              | eq =>
                rw [hgt_c.2.1 hcb]
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c da db none (wc.scale da) wc (by omega) (by omega) hwc (by simp [optAddRight, DyadPos.cmp_self_eq]))
                  (ih c da db none xRemEnd wc (by omega) (by omega) hwc hdec.2.1)
              | gt =>
                refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
                have hsp_le := countSlopeChanges_splitSegsByX_le (sliceSegsX (expandAffineRepeatAux (shiftSegs da db (expandRule rules c)) 0 0 0 reps) xLo xLen) (xBefore.sub (wc.scale da))
                rw [hgt_c.2.2 hcb] at hsp_le
                have hc_mixed : 1 ≤ countSlopeChanges (expandRule rules c) := by
                  obtain ⟨tc, _, hsc⟩ := htg.2 c (by omega)
                  cases tc with
                  | empty => simp only [SlopeTagSpec] at hsc; rw [hsc] at hwc; cases hwc
                  | uniform s0 =>
                    exfalso; simp only [SlopeTagSpec] at hsc
                    have hz := countSlopeChanges_of_all_eq (all_slope_expandAffineRepeatAux_zero hsc.2 0 0 reps)
                    dsimp only at hst; omega
                  | mixed => exact hsc
                have happ := countSlopeChanges_append (shiftSegs da db (expandRule rules c)) (sliceSegsX (shiftSegs da db (expandRule rules c)) none xRemEnd)
                rw [countSlopeChanges_shiftSegs] at happ; omega
        | affineRepeat c a b reps =>
          rw [hr] at hrwf hexp; simp only [SegRule.wf] at hrwf; rw [hexp] at hw hst ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule rules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only; rw [shiftSegs_expandAffineRepeatAux]
            have hwtot : geomSumSpec (wc.scale da) a reps = some (w.scale da) := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw
              simp only [Int.natCast_zero, Int.zero_mul] at hw; rw [geomSumSpec_scale]
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [← hw]; rfl
            have hw_sh_c : segsOptWidth (shiftSegs da db (expandRule rules c)) = some (wc.scale da) := by
              rw [segsOptWidth_shiftSegs, hwc]; rfl
            have hdec := sliceSegsX_expandAffineRepeatAux_decomp (shiftSegs da db (expandRule rules c)) a b reps
              (wc.scale da) (w.scale da) hw_sh_c (by omega) hwtot xLo xLen hle
            dsimp only at hdec ⊢
            generalize hres : findGeomCopy (wc.scale da) (wc.scale da) a 0 reps (optAddRight xLo xLen) none = res at hdec ⊢
            rcases res with ⟨kEnd, xRemEnd, _⟩; dsimp only at hdec ⊢
            have hsh_eq : ∀ k, shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs da db (expandRule rules c)) =
                shiftSegs (da + (k : Int) * a) (db + (k : Int) * b) (expandRule rules c) := fun k => by
              rw [shiftSegs_comp, Int.add_comm ((k : Int) * a) da, Int.add_comm ((k : Int) * b) db]
            have hwk_eq : ∀ k, (wc.scale da).scale ((k : Int) * a) = wc.scale (da + (k : Int) * a) := fun k =>
              DyadPos.scale_add_exp wc da ((k : Int) * a)
            cases hc : xLen.cmp xRemEnd with
            | lt =>
              rw [hdec.2.2.1 hc, hsh_eq kEnd]
              have hle_sub : (optAddRight (some (xRemEnd.sub xLen)) xLen).cmp (wc.scale (da + (kEnd : Int) * a)) ≠ .gt := by
                simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc), ← hwk_eq kEnd]; exact hdec.2.1
              exact ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (some (xRemEnd.sub xLen)) xLen wc (by omega) (by omega) hwc hle_sub
            | eq =>
              rw [hdec.2.2.2.1 hc, hsh_eq kEnd]
              have hx_eq := (DyadPos.cmp_eq_iff _ _).mp hc
              exact ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xLen wc (by omega) (by omega) hwc
                (by simp only [optAddRight, hx_eq, ← hwk_eq kEnd]; exact hdec.2.1)
            | gt =>
              obtain ⟨hk_pos, hgt_c⟩ := hdec.2.2.2.2 hc
              have hk_ne : kEnd ≠ 0 := by omega
              simp only [hk_ne, ↓reduceIte]
              let kPrev := kEnd - 1
              let wPrev := wc.scale (da + (kPrev : Int) * a)
              let xBefore := xLen.sub xRemEnd
              rw [hwk_eq kPrev] at hgt_c
              cases hcb : xBefore.cmp wPrev with
              | lt =>
                rw [hgt_c.1 hcb, hsh_eq kPrev, hsh_eq kEnd]
                have hle1 : (optAddRight (some (wPrev.sub xBefore)) xBefore).cmp wPrev ≠ .gt := by
                  simp only [optAddRight, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hcb), DyadPos.cmp_self_eq]; intro c; cases c
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (some (wPrev.sub xBefore)) xBefore wc (by omega) (by omega) hwc hle1)
                  (ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd wc (by omega) (by omega) hwc (by rw [← hwk_eq kEnd]; exact hdec.2.1))
              | eq =>
                rw [hgt_c.2.1 hcb, hsh_eq kPrev, hsh_eq kEnd]
                exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                  (ih c (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) none wPrev wc (by omega) (by omega) hwc
                    (by simp only [optAddRight, wPrev, DyadPos.cmp_self_eq]; intro h; cases h))
                  (ih c (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) none xRemEnd wc (by omega) (by omega) hwc (by rw [← hwk_eq kEnd]; exact hdec.2.1))
              | gt =>
                refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
                have hsp_le := countSlopeChanges_splitSegsByX_le (sliceSegsX (expandAffineRepeatAux (shiftSegs da db (expandRule rules c)) a b 0 reps) xLo xLen) (xBefore.sub wPrev)
                rw [hgt_c.2.2 hcb, hsh_eq kPrev, hsh_eq kEnd] at hsp_le
                obtain ⟨tc, _, hsc⟩ := htg.2 c (by omega)
                cases tc with
                | empty => simp only [SlopeTagSpec] at hsc; rw [hsc] at hwc; cases hwc
                | mixed =>
                  have happ := countSlopeChanges_append (shiftSegs (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (expandRule rules c))
                    (sliceSegsX (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (expandRule rules c)) none xRemEnd)
                  rw [countSlopeChanges_shiftSegs] at happ; simp only [SlopeTagSpec] at hsc; omega
                | uniform s0 =>
                  simp only [SlopeTagSpec] at hsc
                  have hb_ne : b ≠ 0 := by
                    intro hb0; subst hb0
                    have hz := countSlopeChanges_of_all_eq (all_slope_expandAffineRepeatAux_zero hsc.2 a 0 reps)
                    dsimp only at hst; omega
                  have hall_k : ∀ k seg, seg ∈ shiftSegs (da + (k : Int) * a) (db + (k : Int) * b) (expandRule rules c) →
                      seg.logSlope = s0 + (db + (k : Int) * b) := fun k seg hm => by
                    rcases mem_shiftSegs_iff.mp hm with ⟨t, ht, rfl⟩; simp [hsc.2 t ht]
                  have hw_kEnd : segsOptWidth (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (expandRule rules c)) =
                      some (wc.scale (da + (kEnd : Int) * a)) := by rw [segsOptWidth_shiftSegs, hwc]; rfl
                  have hall_end := all_slope_sliceSegsX_of_le hw_kEnd (hall_k kEnd) none xRemEnd (by rw [← hwk_eq kEnd]; exact hdec.2.1)
                  have hne_end := sliceSegsX_ne_nil (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (expandRule rules c)) none xRemEnd
                  cases hbase : expandRule rules c with
                  | nil => exact absurd hbase hsc.1
                  | cons t ts =>
                    cases hend : sliceSegsX (shiftSegs (da + (kEnd : Int) * a) (db + (kEnd : Int) * b) (t :: ts)) none xRemEnd with
                    | nil => rw [hbase] at hne_end; exact absurd hend hne_end
                    | cons v vs =>
                      let u : Seg := ⟨t.dx.scale (da + (kPrev : Int) * a), t.logSlope + (db + (kPrev : Int) * b)⟩
                      have hu : u ∈ shiftSegs (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (t :: ts) := by
                        simp only [shiftSegs, List.map_cons]; exact List.Mem.head _
                      have hv_sl : v.logSlope = s0 + (db + (kEnd : Int) * b) := by
                        rw [hbase] at hall_end; exact hall_end v (by rw [hend]; exact List.Mem.head _)
                      have hu_sl : u.logSlope = s0 + (db + (kPrev : Int) * b) := by
                        dsimp only [u]; rw [hsc.2 t (by rw [hbase]; exact List.Mem.head _)]
                      have hne_sl : u.logSlope ≠ v.logSlope := by
                        rw [hu_sl, hv_sl]
                        have : (kEnd : Int) * b = (kPrev : Int) * b + b := by
                          rw [show kEnd = kPrev + 1 by omega, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
                        omega
                      rw [hbase, hend] at hsp_le
                      have hpos := countSlopeChanges_pos_of_two_diff (s1 := u) (s2 := v)
                        (List.mem_append_left (v :: vs) hu)
                        (List.mem_append_right (shiftSegs (da + (kPrev : Int) * a) (db + (kPrev : Int) * b) (t :: ts)) (List.Mem.head vs))
                        hne_sl
                      omega
        | cat l r =>
          rw [hr] at hrwf hexp; dsimp only at hrwf hexp ⊢; simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [hsp.2 l (by omega), shiftSegs_append]
          cases hwl : segsOptWidth (expandRule rules l) with
          | none =>
            rw [(segsOptWidth_none_iff _).mp hwl, shiftSegs, List.map_nil, List.nil_append]
            rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
            exact ih r da db xLo xLen w (by omega) (by omega) hw hle
          | some wl0 =>
            have hw_sh_l : segsOptWidth (shiftSegs da db (expandRule rules l)) = some (wl0.scale da) := by
              rw [segsOptWidth_shiftSegs, hwl]; rfl
            have ha := sliceSegsX_append_cases (shiftSegs da db (expandRule rules l))
              (shiftSegs da db (expandRule rules r)) (wl0.scale da) hw_sh_l xLo xLen
            dsimp only
            cases hEnd : (optAddRight xLo xLen).cmp (wl0.scale da) with
            | lt | eq =>
              rw [hEnd] at ha; rw [ha]
              exact ih l da db xLo xLen wl0 (by omega) (by omega) hwl (by rw [hEnd]; intro c; cases c)
            | gt =>
              rw [hEnd] at ha
              rw [segsOptWidth_append, hwl] at hw
              cases hwr : segsOptWidth (expandRule rules r) with
              | none =>
                exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw; exact hle hEnd
              | some wr0 =>
                rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
                rw [DyadPos.scale_add] at hle
                have hle_sub : ((optAddRight xLo xLen).sub (wl0.scale da)).cmp (wr0.scale da) ≠ .gt := by
                  rw [DyadPos.cmp_sub_iff hEnd]; exact hle
                cases xLo with
                | none =>
                  dsimp only [optAddRight] at ha hle_sub ⊢
                  rw [ha, ← sliceSegsX_full hw_sh_l]
                  exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                    (ih l da db none (wl0.scale da) wl0 (by omega) (by omega) hwl (by simp [optAddRight, DyadPos.cmp_self_eq]))
                    (ih r da db none (xLen.sub (wl0.scale da)) wr0 (by omega) (by omega) hwr hle_sub)
                | some lo =>
                  dsimp only [optAddRight] at ha hle_sub ⊢
                  cases hlo : lo.cmp (wl0.scale da) with
                  | gt =>
                    rw [hlo] at ha; rw [ha]
                    have hle_r : (optAddRight (some (lo.sub (wl0.scale da))) xLen).cmp (wr0.scale da) ≠ .gt := by
                      simp only [optAddRight, ← DyadPos.add_sub_right hlo]; exact hle_sub
                    exact ih r da db (some (lo.sub (wl0.scale da))) xLen wr0 (by omega) (by omega) hwr hle_r
                  | eq =>
                    rw [hlo] at ha; rw [ha]
                    have hlo_eq := (DyadPos.cmp_eq_iff _ _).mp hlo
                    have hle_r : xLen.cmp (wr0.scale da) ≠ .gt := by
                      rw [hlo_eq, DyadPos.add_sub_left] at hle_sub; exact hle_sub
                    exact ih r da db none xLen wr0 (by omega) (by omega) hwr hle_r
                  | lt =>
                    rw [hlo] at ha; rw [ha]
                    have hle_l : (optAddRight (some lo) ((wl0.scale da).sub lo)).cmp (wl0.scale da) ≠ .gt := by
                      simp only [optAddRight, DyadPos.add_comm lo, DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo), DyadPos.cmp_self_eq]
                      intro c; cases c
                    exact merge_query_spec (sliceSegsX_ne_nil _ _ _) (sliceSegsX_ne_nil _ _ _)
                      (ih l da db (some lo) ((wl0.scale da).sub lo) wl0 (by omega) (by omega) hwl hle_l)
                      (ih r da db none ((lo.add xLen).sub (wl0.scale da)) wr0 (by omega) (by omega) hwr hle_sub)

theorem queryConstSlopeGlobal_spec (G : SegSLP) (xLo : Option DyadPos) (xLen : DyadPos) :
    let q := queryConstSlopeGlobal G (buildSpans G.rules) (buildTags G.rules) xLo xLen
    let S := sliceSegsX G.expand xLo xLen
    (∀ s, q = some s → ∀ seg ∈ S, seg.logSlope = s) ∧
    (q = none → 1 ≤ countSlopeChanges S) := by
  have hsp := buildSpans_sound G.rules G.wf
  unfold queryConstSlopeGlobal SegSLP.expand; rw [hsp.2 G.root G.hroot]
  cases hw : segsOptWidth (expandRule G.rules G.root) with
  | none =>
    rw [(segsOptWidth_none_iff _).mp hw]
    refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
    injection hs with hEq; subst hEq
    cases xLo <;> (simp only [sliceSegsX, splitSegsByX, cutPrefixByX, segsOptWidth] at hm; cases hm with | head => rfl | tail _ h => cases h)
  | some w1 =>
    dsimp only
    cases hEnd : (optAddRight xLo xLen).cmp w1 with
    | lt | eq =>
      have h := queryConstSlopeRule_spec G.rules G.wf (G.root + 1) G.root 0 0 xLo xLen w1 G.hroot (by omega) hw
        (by rw [DyadPos.scale_zero, hEnd]; intro c; cases c)
      rw [shiftSegs_zero] at h; exact h
    | gt =>
      cases xLo with
      | none =>
        simp only [optAddRight] at hEnd
        have hS : sliceSegsX (expandRule G.rules G.root) none xLen =
            expandRule G.rules G.root ++ [⟨xLen.sub w1, 0⟩] := by
          simp only [sliceSegsX, cutPrefixByX, hw, hEnd]
        rw [hS]
        have hq := queryConstSlopeRule_spec G.rules G.wf (G.root + 1) G.root 0 0 none w1 w1 G.hroot (by omega) hw
          (by simp [optAddRight, DyadPos.scale_zero, DyadPos.cmp_self_eq])
        rw [shiftSegs_zero, sliceSegsX_full hw] at hq
        have htriv : (∀ sl, (some (0 : Int)) = some sl → ∀ seg ∈ ([⟨xLen.sub w1, 0⟩] : List Seg), seg.logSlope = sl) ∧
            ((some (0 : Int)) = none → 1 ≤ countSlopeChanges ([⟨xLen.sub w1, 0⟩] : List Seg)) :=
          ⟨(fun sl hsl seg hm => by injection hsl with hEq; subst hEq; cases hm with | head => rfl | tail _ h => cases h),
           (fun h => by cases h)⟩
        have hne1 : expandRule G.rules G.root ≠ [] := fun h => by rw [h] at hw; cases hw
        have hm := merge_query_spec hne1 (by simp) hq htriv
        cases hqr : queryConstSlopeRule G.rules (buildSpans G.rules) (buildTags G.rules) (G.root + 1) G.root 0 0 none w1 with
        | none =>
          rw [hqr] at hm; exact ⟨(fun _ h => by cases h), fun _ => hm.2 rfl⟩
        | some s =>
          rw [hqr] at hm
          by_cases hs0 : s = 0
          · subst hs0; simp only [↓reduceIte] at hm; exact hm
          · simp only [hs0, ↓reduceIte] at hm
            cases s with
            | ofNat n =>
              cases n with
              | zero => exact absurd rfl hs0
              | succ _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩
            | negSucc _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩
      | some lo =>
        simp only [optAddRight] at hEnd
        dsimp only
        cases hlo : lo.cmp w1 with
        | gt | eq =>
          dsimp only
          have hge := (segsOptWidth_splitSegsByX _ lo w1 hw).2.2 (by rw [hlo]; intro c; cases c)
          simp only [sliceSegsX, hge, cutPrefixByX, segsOptWidth]
          refine ⟨fun s hs seg hm => ?_, fun h => by cases h⟩
          injection hs with hEq; subst hEq; cases hm with | head => rfl | tail _ h => cases h
        | lt =>
          dsimp only
          have hw2 := (segsOptWidth_splitSegsByX _ lo w1 hw).2.1 hlo
          have hgt_rem : xLen.cmp (w1.sub lo) = .gt := by
            have hs : lo.add (w1.sub lo) = w1 := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo)
            rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
          have hS : sliceSegsX (expandRule G.rules G.root) (some lo) xLen =
              sliceSegsX (expandRule G.rules G.root) (some lo) (w1.sub lo) ++ [⟨xLen.sub (w1.sub lo), 0⟩] := by
            simp only [sliceSegsX, cutPrefixByX, hw2, hgt_rem, DyadPos.cmp_self_eq]
            have hge := (segsOptWidth_splitSegsByX _ (w1.sub lo) (w1.sub lo) hw2).2.2 (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
            rw [hge]
          rw [hS]
          have hle_l : (optAddRight (some lo) (w1.sub lo)).cmp (w1.scale 0) ≠ .gt := by
            simp only [optAddRight, DyadPos.scale_zero, DyadPos.add_comm lo,
                       DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo), DyadPos.cmp_self_eq]; intro c; cases c
          have hq := queryConstSlopeRule_spec G.rules G.wf (G.root + 1) G.root 0 0 (some lo) (w1.sub lo) w1 G.hroot (by omega) hw hle_l
          rw [shiftSegs_zero] at hq
          have htriv : (∀ sl, (some (0 : Int)) = some sl → ∀ seg ∈ ([⟨xLen.sub (w1.sub lo), 0⟩] : List Seg), seg.logSlope = sl) ∧
              ((some (0 : Int)) = none → 1 ≤ countSlopeChanges ([⟨xLen.sub (w1.sub lo), 0⟩] : List Seg)) :=
            ⟨(fun sl hsl seg hm => by injection hsl with hEq; subst hEq; cases hm with | head => rfl | tail _ h => cases h),
             (fun h => by cases h)⟩
          have hm := merge_query_spec (sliceSegsX_ne_nil _ _ _) (by simp) hq htriv
          cases hqr : queryConstSlopeRule G.rules (buildSpans G.rules) (buildTags G.rules) (G.root + 1) G.root 0 0 (some lo) (w1.sub lo) with
          | none => rw [hqr] at hm; exact ⟨(fun _ h => by cases h), fun _ => hm.2 rfl⟩
          | some s =>
            rw [hqr] at hm
            by_cases hs0 : s = 0
            · subst hs0; simp only [↓reduceIte] at hm; exact hm
            · simp only [hs0, ↓reduceIte] at hm
              cases s with
              | ofNat n =>
                cases n with
                | zero => exact absurd rfl hs0
                | succ _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩
              | negSucc _ => exact ⟨(fun _ h => by cases h), fun _ => hm.2 trivial⟩

-- =============================================================================
-- Exact Compressed DAG Domain Splitting (`splitRuleByXAux`) & Slicing (`sliceRuleByXAux`)
-- =============================================================================

def splitRuleByXAux (origRules : List SegRule) (spans : List SegSpan) :
    Nat → List SegRule → Nat → DyadPos → List SegRule × Nat × Nat
  | 0, cur, _, _ => let n := cur.length; (cur ++ [.empty], n, n)
  | fuel + 1, cur, idx, xCut =>
    match origRules[idx]? with
    | none | some .empty => let n := cur.length; (cur ++ [.empty], n, n)
    | some (.single s) =>
      let n := cur.length
      match xCut.cmp s.dx with
      | .lt => (cur ++ [.single ⟨xCut, s.logSlope⟩, .single ⟨s.dx.sub xCut, s.logSlope⟩], n, n + 1)
      | _ => (cur ++ [.empty], idx, n)
    | some (.geomRun dx0 a s0 b len) =>
      let n := cur.length
      if len = 0 then (cur ++ [.empty], n, n)
      else
        let (k, xRem, _) := findGeomCopy dx0 dx0 a 0 len xCut none
        let wk := dx0.scale ((k : Int) * a)
        let sk := s0 + (k : Int) * b
        match xRem.cmp wk with
        | .lt =>
          let extra : List SegRule :=
            [ .geomRun dx0 a s0 b k
            , .single ⟨xRem, sk⟩
            , .cat n (n + 1)
            , .single ⟨wk.sub xRem, sk⟩
            , .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1)
            , .cat (n + 3) (n + 4) ]
          (cur ++ extra, n + 2, n + 5)
        | _ =>
          let extra : List SegRule :=
            [ .geomRun dx0 a s0 b (k + 1)
            , .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1) ]
          (cur ++ extra, n, n + 1)
    | some (.shift c da db) =>
      let (cur1, l1, r1) := splitRuleByXAux origRules spans fuel cur c (xCut.scale (-da))
      let n := cur1.length
      (cur1 ++ [.shift l1 da db, .shift r1 da db], n, n + 1)
    | some (.repeat c reps) =>
      let n0 := cur.length
      if reps = 0 then (cur ++ [.empty], n0, n0)
      else
        match spans[c]? with
        | some (some wc, _) =>
          let (k, xRem, _) := findGeomCopy wc wc 0 0 reps xCut none
          match xRem.cmp wc with
          | .lt =>
            let (cur1, cl, cr) := splitRuleByXAux origRules spans fuel cur c xRem
            let n := cur1.length
            let extra : List SegRule :=
              [ .repeat c k, .cat n cl, .repeat c (reps - k - 1), .cat cr (n + 2) ]
            (cur1 ++ extra, n + 1, n + 3)
          | _ =>
            let extra : List SegRule := [.repeat c (k + 1), .repeat c (reps - k - 1)]
            (cur ++ extra, n0, n0 + 1)
        | _ => (cur ++ [.empty], n0, n0)
    | some (.affineRepeat c a b reps) =>
      let n0 := cur.length
      if reps = 0 then (cur ++ [.empty], n0, n0)
      else
        match spans[c]? with
        | some (some wc, _) =>
          let (k, xRem, _) := findGeomCopy wc wc a 0 reps xCut none
          let wk := wc.scale ((k : Int) * a)
          match xRem.cmp wk with
          | .lt =>
            let (cur1, cl, cr) := splitRuleByXAux origRules spans fuel cur c (xRem.scale (-((k : Int) * a)))
            let n := cur1.length
            let extra : List SegRule :=
              [ .affineRepeat c a b k
              , .shift cl ((k : Int) * a) ((k : Int) * b)
              , .cat n (n + 1)
              , .shift cr ((k : Int) * a) ((k : Int) * b)
              , .affineRepeat c a b (reps - k - 1)
              , .shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b)
              , .cat (n + 3) (n + 5) ]
            (cur1 ++ extra, n + 2, n + 6)
          | _ =>
            let extra : List SegRule :=
              [ .affineRepeat c a b (k + 1)
              , .affineRepeat c a b (reps - k - 1)
              , .shift (n0 + 1) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) ]
            (cur ++ extra, n0, n0 + 2)
        | _ => (cur ++ [.empty], n0, n0)
    | some (.cat l r) =>
      match spans[l]? with
      | some (none, _) => splitRuleByXAux origRules spans fuel cur r xCut
      | some (some wl, _) =>
        match xCut.cmp wl with
        | .lt =>
          let (cur1, ll, lr) := splitRuleByXAux origRules spans fuel cur l xCut
          let n := cur1.length
          (cur1 ++ [.cat lr r], ll, n)
        | .eq => (cur, l, r)
        | .gt =>
          let (cur1, rl, rr) := splitRuleByXAux origRules spans fuel cur r (xCut.sub wl)
          let n := cur1.length
          (cur1 ++ [.cat l rl], n, rr)
      | none => let n := cur.length; (cur ++ [.empty], n, n)

theorem splitRuleByXAux_spec (origRules : List SegRule) (hwfO : SegRulesWF origRules) :
    ∀ (fuel : Nat) (cur : List SegRule) (idx : Nat) (xCut W : DyadPos),
      (∃ ext, cur = origRules ++ ext) →
      SegRulesWF cur →
      idx < origRules.length → idx < fuel →
      segsOptWidth (expandRule origRules idx) = some W →
      xCut.cmp W = .lt →
      let res := splitRuleByXAux origRules (buildSpans origRules) fuel cur idx xCut
      (∃ ext, res.1 = cur ++ ext) ∧
      SegRulesWF res.1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
      res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
      expandRule res.1 res.2.1 = (splitSegsByX (expandRule origRules idx) xCut).1 ∧
      expandRule res.1 res.2.2 = (splitSegsByX (expandRule origRules idx) xCut).2 ∧
      res.1.length ≤ cur.length + 7 * (ruleDepth origRules idx + 1) := by
  have hsp := buildSpans_sound origRules hwfO
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro cur idx xCut W hpre hwfC hi hf hw hlt
    have hcur_len : origRules.length ≤ cur.length := by rcases hpre with ⟨ext, rfl⟩; simp
    have hM_ge : ∀ r ∈ origRules, r.repsOf ≤ cur.foldl (fun acc x => max acc x.repsOf) 1 := by
      intro r hr; rcases hpre with ⟨ext, rfl⟩
      exact foldl_max_mem (origRules ++ ext) 1 r (List.mem_append_left ext hr)
    unfold splitRuleByXAux
    rw [List.getElem?_eq_getElem hi]
    have hrwf := hwfO idx hi
    have hexp := expandRule_eq_of_wf hwfO hi
    have hdep := ruleDepth_eq_of_wf hwfO hi
    have hrm := hM_ge (origRules[idx]'hi) (List.getElem_mem hi)
    cases hr : origRules[idx]'hi with
    | empty => rw [hr] at hexp; rw [hexp] at hw; cases hw
    | single s =>
      rw [hr] at hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
      rw [hexp] at hw ⊢; simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      rw [hlt]; dsimp only
      let extra : List SegRule := [.single ⟨xCut, s.logSlope⟩, .single ⟨s.dx.sub xCut, s.logSlope⟩]
      have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
        rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> trivial)
      have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur extra (fun r hr' => by
          have h1 := foldl_max_ge cur 1
          simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl <;> exact h1)
      have hg0 : (cur ++ extra)[cur.length]? = some (.single ⟨xCut, s.logSlope⟩) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
      have hg1 : (cur ++ extra)[cur.length + 1]? = some (.single ⟨s.dx.sub xCut, s.logSlope⟩) := by
        rw [List.getElem?_append_right (by omega)]; simp [extra]
      refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp [hdep]⟩
      · rw [expandRule_eq_of_getElem? hwf' hg0]; simp [splitSegsByX, hlt]
      · rw [expandRule_eq_of_getElem? hwf' hg1]; simp [splitSegsByX, hlt]
    | geomRun dx0 a s0 b len =>
      rw [hr] at hexp hdep hrm; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hrm ⊢
      rw [hexp] at hw ⊢
      have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
      simp only [hlen_ne, ↓reduceIte]
      rw [expandGeomRunAux_eq_affineRepeat] at hw ⊢
      have hwtot : geomSumSpec dx0 a len = some W := by
        rw [segsOptWidth_expandAffineRepeatAux] at hw; simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
        cases hg : geomSumSpec dx0 a len with
        | none => rw [hg] at hw; cases hw
        | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
      have hspG := splitSegsByX_expandAffineRepeatAux [⟨dx0, s0⟩] a b len dx0 W xCut rfl (by omega) hwtot hlt
      dsimp only at hspG ⊢
      generalize hres : findGeomCopy dx0 dx0 a 0 len xCut none = res at hspG ⊢
      rcases res with ⟨k, xRem, _⟩; dsimp only at hspG ⊢
      obtain ⟨hk_lt, hrem_le, hsp_eq⟩ := hspG
      have h1 := foldl_max_ge cur 1
      have hrem_cmp_scale : (xRem.scale (-((k : Int) * a))).cmp dx0 = xRem.cmp (dx0.scale ((k : Int) * a)) := by
        have h := DyadPos.cmp_scale xRem (dx0.scale ((k : Int) * a)) (-((k : Int) * a))
        rw [DyadPos.scale_add_exp, show (k : Int) * a + -((k : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
      cases hcx : xRem.cmp (dx0.scale ((k : Int) * a)) with
      | gt => exact absurd hcx hrem_le
      | lt =>
        let n := cur.length
        let extra : List SegRule :=
          [ .geomRun dx0 a s0 b k, .single ⟨xRem, s0 + (k : Int) * b⟩, .cat n (n + 1),
            .single ⟨(dx0.scale ((k : Int) * a)).sub xRem, s0 + (k : Int) * b⟩,
            .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1),
            .cat (n + 3) (n + 4) ]
        have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by simp [extra] at hj; omega) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> simp [extra, SegRule.wf, n])
        have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur extra (fun r hr' => by
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
        have hg : ∀ j < 6, (cur ++ extra)[n + j]? = extra[j]? := fun j _ => by
          rw [List.getElem?_append_right (by omega), show n + j - cur.length = j by omega]
        refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp [hdep]⟩
        · rw [hsp_eq]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
          have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
          rw [expandRule_eq_of_getElem? hwf' h0, expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
          rw [expandGeomRunAux_eq_affineRepeat]; congr 1
          simp only [splitSegsByX, hrem_cmp_scale, hcx, shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp,
                     show -((k : Int) * a) + (k : Int) * a = 0 by omega, DyadPos.scale_zero]
        · rw [hsp_eq]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 5 (by omega))]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega)), expandRule_eq_of_getElem? hwf' (hg 4 (by omega))]
          dsimp only; congr 1
          · simp only [splitSegsByX, hrem_cmp_scale, hcx, shiftSegs, List.map_cons, List.map_nil]
            congr 1; congr 1
            have hsub := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt (by rw [hrem_cmp_scale]; exact hcx)) ((k : Int) * a)
            rw [DyadPos.scale_add_exp, show -((k : Int) * a) + (k : Int) * a = 0 by omega, DyadPos.scale_zero] at hsub
            exact hsub
          · rw [expandGeomRunAux_offset, Nat.add_zero, expandGeomRunAux_eq_affineRepeat,
                shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero]
      | eq =>
        let n := cur.length
        let extra : List SegRule :=
          [ .geomRun dx0 a s0 b (k + 1),
            .geomRun (dx0.scale (((k + 1 : Nat) : Int) * a)) a (s0 + ((k + 1 : Nat) : Int) * b) b (len - k - 1) ]
        have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> trivial)
        have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur extra (fun r hr' => by
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
        have hg : ∀ j < 2, (cur ++ extra)[n + j]? = extra[j]? := fun j _ => by
          rw [List.getElem?_append_right (by omega), show n + j - cur.length = j by omega]
        refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp [hdep]⟩
        · rw [hsp_eq]; dsimp only
          have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
          rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
          rw [expandGeomRunAux_eq_affineRepeat, expandAffineRepeatAux_split]
          simp only [Nat.zero_add, expandAffineRepeatAux, List.append_nil, splitSegsByX, hrem_cmp_scale, hcx]
        · rw [hsp_eq]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
          simp only [splitSegsByX, hrem_cmp_scale, hcx]
          rw [show shiftSegs ((k : Int) * a) ((k : Int) * b) [] = [] from rfl, List.nil_append]
          rw [expandGeomRunAux_offset, Nat.add_zero, expandGeomRunAux_eq_affineRepeat,
              shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero]
    | shift c da db =>
      rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      rw [segsOptWidth_shiftSegs] at hw
      cases hwc : segsOptWidth (expandRule origRules c) with
      | none => rw [hwc] at hw; cases hw
      | some wc =>
        rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
        have hlt_c : (xCut.scale (-da)).cmp wc = .lt := by
          have hsc := DyadPos.cmp_scale xCut (wc.scale da) (-da)
          rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
          rw [hsc]; exact hlt
        have hrec := ih cur c (xCut.scale (-da)) wc hpre hwfC (by omega) (by omega) hwc hlt_c
        dsimp only at hrec ⊢
        generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur c (xCut.scale (-da)) = res at hrec ⊢
        rcases res with ⟨cur1, l1, r1⟩; dsimp only at hrec ⊢
        obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hr1, hexpL, hexpR, hlen1⟩ := hrec
        let n := cur1.length
        let extra : List SegRule := [.shift l1 da db, .shift r1 da db]
        have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> (simp [extra, SegRule.wf]; omega))
        have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur1 extra (fun r hr' => by
            have h1 := foldl_max_ge cur1 1
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl <;> exact h1)
        have hg0 : (cur1 ++ extra)[n]? = some (.shift l1 da db) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
        have hg1 : (cur1 ++ extra)[n + 1]? = some (.shift r1 da db) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n]
        refine ⟨⟨e1 ++ extra, by rw [he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                by simp, by simp, ?_, ?_, ?_⟩
        · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwf1 extra l1 hl1, hexpL, splitSegsByX_shiftSegs]
        · rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_append_prefix hwf1 extra r1 hr1, hexpR, splitSegsByX_shiftSegs]
        · simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega
    | «repeat» c reps =>
      rw [hr] at hrwf hexp hdep hrm; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hrm ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
      simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
      cases hwc : segsOptWidth (expandRule origRules c) with
      | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
      | some wc =>
        dsimp only
        have hwtot : geomSumSpec wc 0 reps = some W := by
          rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
          cases hg : geomSumSpec wc 0 reps with
          | none => rw [hg] at hw; cases hw
          | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
        have hspA := splitSegsByX_expandAffineRepeatAux (expandRule origRules c) 0 0 reps wc W xCut hwc (by omega) hwtot hlt
        dsimp only at hspA ⊢
        generalize hres : findGeomCopy wc wc 0 0 reps xCut none = res at hspA ⊢
        rcases res with ⟨k, xRem, _⟩; dsimp only at hspA ⊢
        simp only [Int.mul_zero, Int.neg_zero, DyadPos.scale_zero, shiftSegs_zero] at hspA
        obtain ⟨hk_lt, hrem_le, hsp_eq⟩ := hspA
        cases hcx : xRem.cmp wc with
        | gt => exact absurd hcx hrem_le
        | lt =>
          have hrec := ih cur c xRem wc hpre hwfC (by omega) (by omega) hwc hcx
          dsimp only at hrec ⊢
          generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur c xRem = res1 at hrec ⊢
          rcases res1 with ⟨cur1, cl, cr⟩; dsimp only at hrec ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hcl, hcr, hexpL, hexpR, hlen1⟩ := hrec
          have hc_lt1 : c < cur1.length := by rw [he1]; simp; omega
          have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
          have hexpC1 : expandRule cur1 c = expandRule origRules c := by
            rcases hpre1 with ⟨e0, he0⟩; rw [he0]; exact expandRule_append_prefix hwfO e0 c (by omega)
          let n := cur1.length
          let extra : List SegRule := [.repeat c k, .cat n cl, .repeat c (reps - k - 1), .cat cr (n + 2)]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by simp [extra] at hj; omega) with rfl | rfl | rfl | rfl <;>
              (simp [extra, SegRule.wf, n]; omega))
          have hM1 : reps ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := by
            have hmem : (origRules[idx]'hi) ∈ cur1 := by
              rw [he1]; rcases hpre with ⟨e0, rfl⟩
              exact List.mem_append_left e1 (List.mem_append_left e0 (List.getElem_mem hi))
            have hm := foldl_max_mem cur1 1 _ hmem
            rw [hr] at hm; exact hm
          have h1 := foldl_max_ge cur1 1
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl
              · exact Nat.le_trans (show k ≤ reps by omega) hM1
              · exact h1
              · exact Nat.le_trans (show reps - k - 1 ≤ reps by omega) hM1
              · exact h1)
          have hg : ∀ j < 4, (cur1 ++ extra)[n + j]? = extra[j]? := fun j _ => by
            rw [List.getElem?_append_right (by omega), show n + j - cur1.length = j by omega]
          refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
            have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
            rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cl hcl, hexpL]
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cr hcr, hexpR]
        | eq =>
          let n0 := cur.length
          let extra : List SegRule := [.repeat c (k + 1), .repeat c (reps - k - 1)]
          have hc_lt : c < cur.length := by omega
          have hexpC : expandRule cur c = expandRule origRules c := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl <;> (simp [extra, SegRule.wf]; omega))
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
          have hg0 : (cur ++ extra)[n0]? = some (.repeat c (k + 1)) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          have hg1 : (cur ++ extra)[n0 + 1]? = some (.repeat c (reps - k - 1)) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n0]
          have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) xRem wc hwc).2.2 (by rw [hcx]; intro hc; cases hc)
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq, hge]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC, expandAffineRepeatAux_split]
            simp [expandAffineRepeatAux, shiftSegs_zero]
          · rw [hsp_eq, hge]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC, List.nil_append]
    | affineRepeat c a b reps =>
      rw [hr] at hrwf hexp hdep hrm; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hrm ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
      simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
      cases hwc : segsOptWidth (expandRule origRules c) with
      | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
      | some wc =>
        dsimp only
        have hwtot : geomSumSpec wc a reps = some W := by
          rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
          cases hg : geomSumSpec wc a reps with
          | none => rw [hg] at hw; cases hw
          | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
        have hspA := splitSegsByX_expandAffineRepeatAux (expandRule origRules c) a b reps wc W xCut hwc (by omega) hwtot hlt
        dsimp only at hspA ⊢
        generalize hres : findGeomCopy wc wc a 0 reps xCut none = res at hspA ⊢
        rcases res with ⟨k, xRem, _⟩; dsimp only at hspA ⊢
        obtain ⟨hk_lt, hrem_le, hsp_eq⟩ := hspA
        have hsc_cmp : (xRem.scale (-((k : Int) * a))).cmp wc = xRem.cmp (wc.scale ((k : Int) * a)) := by
          have h := DyadPos.cmp_scale xRem (wc.scale ((k : Int) * a)) (-((k : Int) * a))
          rw [DyadPos.scale_add_exp, show (k : Int) * a + -((k : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
        cases hcx : xRem.cmp (wc.scale ((k : Int) * a)) with
        | gt => exact absurd hcx hrem_le
        | lt =>
          have hlt_c : (xRem.scale (-((k : Int) * a))).cmp wc = .lt := by rw [hsc_cmp]; exact hcx
          have hrec := ih cur c (xRem.scale (-((k : Int) * a))) wc hpre hwfC (by omega) (by omega) hwc hlt_c
          dsimp only at hrec ⊢
          generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur c (xRem.scale (-((k : Int) * a))) = res1 at hrec ⊢
          rcases res1 with ⟨cur1, cl, cr⟩; dsimp only at hrec ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hcl, hcr, hexpL, hexpR, hlen1⟩ := hrec
          have hc_lt1 : c < cur1.length := by rw [he1]; simp; omega
          have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
          have hexpC1 : expandRule cur1 c = expandRule origRules c := by
            rcases hpre1 with ⟨e0, he0⟩; rw [he0]; exact expandRule_append_prefix hwfO e0 c (by omega)
          let n := cur1.length
          let extra : List SegRule :=
            [ .affineRepeat c a b k, .shift cl ((k : Int) * a) ((k : Int) * b), .cat n (n + 1),
              .shift cr ((k : Int) * a) ((k : Int) * b), .affineRepeat c a b (reps - k - 1),
              .shift (n + 4) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b), .cat (n + 3) (n + 5) ]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by simp [extra] at hj; omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [extra, SegRule.wf, n]; try omega))
          have hM1 : reps ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 := by
            have hmem : (origRules[idx]'hi) ∈ cur1 := by
              rw [he1]; rcases hpre with ⟨e0, rfl⟩
              exact List.mem_append_left e1 (List.mem_append_left e0 (List.getElem_mem hi))
            have hm := foldl_max_mem cur1 1 _ hmem
            rw [hr] at hm; exact hm
          have h1 := foldl_max_ge cur1 1
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Nat.le_trans (show k ≤ reps by omega) hM1
              · exact h1
              · exact h1
              · exact h1
              · exact Nat.le_trans (show reps - k - 1 ≤ reps by omega) hM1
              · exact h1
              · exact h1)
          have hg : ∀ j < 7, (cur1 ++ extra)[n + j]? = extra[j]? := fun j _ => by
            rw [List.getElem?_append_right (by omega), show n + j - cur1.length = j by omega]
          refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
            have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
            rw [expandRule_eq_of_getElem? hwf' h0, expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cl hcl, hexpL]
          · rw [hsp_eq]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 6 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega)), expandRule_eq_of_getElem? hwf' (hg 5 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 4 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwf1 extra c hc_lt1, hexpC1,
                expandRule_append_prefix hwf1 extra cr hcr, hexpR]
        | eq =>
          let n0 := cur.length
          let extra : List SegRule :=
            [ .affineRepeat c a b (k + 1), .affineRepeat c a b (reps - k - 1),
              .shift (n0 + 1) (((k + 1 : Nat) : Int) * a) (((k + 1 : Nat) : Int) * b) ]
          have hc_lt : c < cur.length := by omega
          have hexpC : expandRule cur c = expandRule origRules c := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp [extra] at hj; omega) with rfl | rfl | rfl <;> (simp [extra, SegRule.wf, n0]; try omega))
          have h1 := foldl_max_ge cur 1
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl <;> (simp only [SegRule.repsOf]; omega))
          have hg : ∀ j < 3, (cur ++ extra)[n0 + j]? = extra[j]? := fun j _ => by
            rw [List.getElem?_append_right (by omega), show n0 + j - cur.length = j by omega]
          have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) (xRem.scale (-((k : Int) * a))) wc hwc).2.2
            (by rw [hsc_cmp, hcx]; intro hc; cases hc)
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [hsp_eq, hge]; dsimp only
            have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
            rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC, expandAffineRepeatAux_split]
            simp [expandAffineRepeatAux]
          · rw [hsp_eq, hge]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
            rw [expandRule_append_prefix hwfC extra c hc_lt, hexpC]
            simp [shiftSegs]
    | cat l r =>
      rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
      simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
      rw [hsp.2 l (by omega)]
      have happ := splitSegsByX_append (expandRule origRules l) (expandRule origRules r) xCut
      cases hwl : segsOptWidth (expandRule origRules l) with
      | none =>
        rw [hwl] at happ; rw [happ]; rw [segsOptWidth_append, hwl] at hw; simp only [optAddPos] at hw
        dsimp only
        have hrec := ih cur r xCut W hpre hwfC (by omega) (by omega) hw hlt
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
        have hlen := hrec.2.2.2.2.2.2.2; rw [hdep]; omega
      | some wl =>
        rw [hwl] at happ; dsimp only at happ ⊢
        cases hcmp : xCut.cmp wl with
        | lt =>
          rw [hcmp] at happ; dsimp only at happ
          have hrec := ih cur l xCut wl hpre hwfC (by omega) (by omega) hwl hcmp
          dsimp only at hrec ⊢
          generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur l xCut = res1 at hrec ⊢
          rcases res1 with ⟨cur1, ll, lr⟩; dsimp only at hrec ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hll, hlr, hexpL, hexpR, hlen1⟩ := hrec
          have hr_lt1 : r < cur1.length := by rw [he1]; simp; omega
          have hexpR1 : expandRule cur1 r = expandRule origRules r := by
            rcases hpre with ⟨e0, rfl⟩; rw [he1, List.append_assoc]; exact expandRule_append_prefix hwfO (e0 ++ e1) r (by omega)
          let n := cur1.length
          let extra : List SegRule := [.cat lr r]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            have : j = 0 := by simp [extra] at hj; omega
            subst this; simp [extra, SegRule.wf]; omega)
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun x hx => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact foldl_max_ge cur1 1)
          have hg0 : (cur1 ++ extra)[n]? = some (.cat lr r) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          refine ⟨⟨e1 ++ extra, by rw [he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp; omega, by simp, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
          · rw [happ, expandRule_append_prefix hwf1 extra ll hll, hexpL]
          · rw [happ, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [expandRule_append_prefix hwf1 extra lr hlr,
                expandRule_append_prefix hwf1 extra r hr_lt1, hexpR, hexpR1]
        | eq =>
          rw [hcmp] at happ; dsimp only at happ
          have hexpL : expandRule cur l = expandRule origRules l := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 l (by omega)
          have hexpR : expandRule cur r = expandRule origRules r := by
            rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 r (by omega)
          have hll := hrwf.1; have hrr := hrwf.2
          dsimp only
          refine ⟨⟨[], by simp⟩, hwfC, Nat.le_refl _, by omega, by omega, by rw [happ, hexpL], by rw [happ, hexpR], by omega⟩
        | gt =>
          rw [hcmp] at happ; dsimp only at happ
          rw [segsOptWidth_append, hwl] at hw
          cases hwr : segsOptWidth (expandRule origRules r) with
          | none =>
            exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
            rw [hcmp] at hlt; cases hlt
          | some wr =>
            rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
            have hlt_r : (xCut.sub wl).cmp wr = .lt := by rw [DyadPos.cmp_sub_iff hcmp]; exact hlt
            have hrec := ih cur r (xCut.sub wl) wr hpre hwfC (by omega) (by omega) hwr hlt_r
            dsimp only at hrec ⊢
            generalize hsub : splitRuleByXAux origRules (buildSpans origRules) fuel cur r (xCut.sub wl) = res1 at hrec ⊢
            rcases res1 with ⟨cur1, rl, rr⟩; dsimp only at hrec ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hrl, hrr, hexpL, hexpR, hlen1⟩ := hrec
            have hl_lt1 : l < cur1.length := by rw [he1]; simp; omega
            have hexpL1 : expandRule cur1 l = expandRule origRules l := by
              rcases hpre with ⟨e0, rfl⟩; rw [he1, List.append_assoc]; exact expandRule_append_prefix hwfO (e0 ++ e1) l (by omega)
            let n := cur1.length
            let extra : List SegRule := [.cat l rl]
            have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
              have : j = 0 := by simp [extra] at hj; omega
              subst this; simp [extra, SegRule.wf]; omega)
            have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur1 extra (fun x hx => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact foldl_max_ge cur1 1)
            have hg0 : (cur1 ++ extra)[n]? = some (.cat l rl) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
            refine ⟨⟨e1 ++ extra, by rw [he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                    by simp, by simp; omega, ?_, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
            · rw [happ, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
              rw [expandRule_append_prefix hwf1 extra l hl_lt1,
                  expandRule_append_prefix hwf1 extra rl hrl, hexpL1, hexpL]
            · rw [happ, expandRule_append_prefix hwf1 extra rr hrr, hexpR]

-- Two-cut slice decomposition of `expandAffineRepeatAux` for `sliceRuleByXAux`:
theorem sliceSegsX_expandAffineRepeatAux_twoCuts (base : List Seg) (a b : Int) (reps : Nat)
    (wc wTot lo xLen : DyadPos) (hwc : segsOptWidth base = some wc) (hreps : 1 ≤ reps)
    (hwtot : geomSumSpec wc a reps = some wTot) (hlt : (lo.add xLen).cmp wTot = .lt) :
    let res1 := findGeomCopy wc wc a 0 reps lo none
    let res2 := findGeomCopy wc wc a 0 reps (lo.add xLen) none
    let k1 := res1.1; let r1 := res1.2.1
    let k2 := res2.1; let r2 := res2.2.1
    k1 ≤ k2 ∧ k2 < reps ∧
    r1.cmp (wc.scale ((k1 : Int) * a)) ≠ .gt ∧
    r2.cmp (wc.scale ((k2 : Int) * a)) ≠ .gt ∧
    (k1 = k2 →
      r1.cmp r2 = .lt ∧ r2.sub r1 = xLen ∧
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) (some lo) xLen =
      shiftSegs ((k1 : Int) * a) ((k1 : Int) * b)
        (sliceSegsX base (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a))))) ∧
    (k1 < k2 →
      sliceSegsX (expandAffineRepeatAux base a b 0 reps) (some lo) xLen =
      shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX base (r1.scale (-((k1 : Int) * a)))).2 ++
      shiftSegs (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (k2 - k1 - 1)) ++
      shiftSegs ((k2 : Int) * a) ((k2 : Int) * b) (splitSegsByX base (r2.scale (-((k2 : Int) * a)))).1) := by
  have hlt_lo : lo.cmp wTot = .lt := DyadPos.cmp_lt_trans (DyadPos.cmp_lt_add_right lo xLen) hlt
  have hsp1 := splitSegsByX_expandAffineRepeatAux base a b reps wc wTot lo hwc hreps hwtot hlt_lo
  have hsp2 := splitSegsByX_expandAffineRepeatAux base a b reps wc wTot (lo.add xLen) hwc hreps hwtot hlt
  have hinv1 := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 lo none
  have hinv2 := liftCopyAux_geomSum_eq wc wc a 0 reps (log2Nat reps + 1) 0 (lo.add xLen) none
  dsimp only [findGeomCopy] at hsp1 hsp2 hinv1 hinv2 ⊢
  generalize hres1 : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 lo none = res1 at hsp1 hinv1 ⊢
  generalize hres2 : liftCopyAux a 0 reps (buildPow2Table wc wc a 0 (log2Nat reps + 1)) 0 (lo.add xLen) none = res2 at hsp2 hinv2 ⊢
  rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩
  dsimp only at hsp1 hsp2 hinv1 hinv2 ⊢
  obtain ⟨hk1_lt, hr1_le, hsp1_eq⟩ := hsp1
  obtain ⟨hk2_lt, hr2_le, hsp2_eq⟩ := hsp2
  simp only [geomSumSpec, optAddPos] at hinv1 hinv2
  -- Prove `k1 ≤ k2`: if `k2 < k1`, then `lo + xLen ≤ geomSum(k2 + 1) ≤ geomSum(k1) < lo`, contradiction!
  have hgeom_mono : ∀ m1 m2 (d1 d2 : DyadPos), m1 < m2 → geomSumSpec wc a m1 = some d1 → geomSumSpec wc a m2 = some d2 → d1.cmp d2 = .lt := by
    intro m1 m2 d1 d2 hltm h1 h2
    rw [show m2 = m1 + (m2 - m1) by omega, geomSumSpec_add, h1] at h2
    obtain ⟨dR, hdR⟩ := geomSumSpec_some_of_pos wc a (n := m2 - m1) (by omega)
    rw [hdR] at h2; simp only [optScalePos, optAddPos, Option.some.injEq] at h2
    rw [← h2]; exact DyadPos.cmp_lt_add_right d1 _
  have hgeom_le : ∀ m1 m2 (d1 d2 : DyadPos), m1 ≤ m2 → geomSumSpec wc a m1 = some d1 → geomSumSpec wc a m2 = some d2 → d1.cmp d2 ≠ .gt := by
    intro m1 m2 d1 d2 hlem h1 h2
    by_cases he : m1 = m2
    · subst he; rw [h1] at h2; injection h2 with hEq; subst hEq; rw [DyadPos.cmp_self_eq]; intro c; cases c
    · rw [hgeom_mono m1 m2 d1 d2 (by omega) h1 h2]; intro c; cases c
  have hlt_lo_end : lo.cmp (lo.add xLen) = .lt := DyadPos.cmp_lt_add_right lo xLen
  have hk_le : k1 ≤ k2 := by
    by_cases hle : k1 ≤ k2
    · exact hle
    · exfalso
      have hk2_lt_k1 : k2 + 1 ≤ k1 := by omega
      obtain ⟨d1, hd1⟩ := geomSumSpec_some_of_pos wc a (n := k1) (by omega)
      obtain ⟨d2, hd2⟩ := geomSumSpec_some_of_pos wc a (n := k2 + 1) (by omega)
      have hlo_gt_d1 : d1.cmp lo = .lt := by
        rw [hd1] at hinv1; simp only [Option.some.injEq] at hinv1
        rw [← hinv1]; exact DyadPos.cmp_lt_add_right d1 r1
      have hend_le_d2 : (lo.add xLen).cmp d2 ≠ .gt := by
        cases hk2z : k2 with
        | zero =>
          subst hk2z; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv2 hd2
          simp only [Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero] at hr2_le hd2
          rw [← hinv2, ← hd2]; exact hr2_le
        | succ m2 =>
          obtain ⟨d2', hd2'⟩ := geomSumSpec_some_of_pos wc a (n := m2 + 1) (by omega)
          rw [hk2z] at hinv2 hd2; rw [hd2'] at hinv2
          rw [show geomSumSpec wc a (m2 + 1 + 1) = optAddPos (geomSumSpec wc a (m2 + 1)) (some (wc.scale (((m2 + 1 : Nat) : Int) * a))) from rfl, hd2'] at hd2
          simp only [optAddPos, Option.some.injEq] at hinv2 hd2
          rw [← hinv2, ← hd2, DyadPos.cmp_add_left, ← hk2z]; exact hr2_le
      have h1 := DyadPos.cmp_le_lt_trans (hgeom_le (k2 + 1) k1 d2 d1 hk2_lt_k1 hd2 hd1) hlo_gt_d1
      have h2 := DyadPos.cmp_lt_trans h1 hlt_lo_end
      exact hend_le_d2 (DyadPos.cmp_flip_lt_gt h2)
  have hwtot_ar : segsOptWidth (expandAffineRepeatAux base a b 0 reps) = some wTot := by
    rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwtot]; simp [optScalePos, DyadPos.scale_zero]
  have hslice_eq : sliceSegsX (expandAffineRepeatAux base a b 0 reps) (some lo) xLen =
      (splitSegsByX (splitSegsByX (expandAffineRepeatAux base a b 0 reps) (lo.add xLen)).1 lo).2 := by
    have hw2 := (segsOptWidth_splitSegsByX _ lo wTot hwtot_ar).2.1 hlt_lo
    have hlt_rem : xLen.cmp (wTot.sub lo) = .lt := by
      have hs : lo.add (wTot.sub lo) = wTot := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
      rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hlt
    simp only [sliceSegsX, cutPrefixByX_of_le hw2 (by rw [hlt_rem]; intro c; cases c)]
    exact (splitSegsByX_slice_eq _ lo xLen).1.symm
  refine ⟨hk_le, hk2_lt, hr1_le, hr2_le, ?_, ?_⟩
  · intro heqk; subst heqk
    have hr12 : r1.add xLen = r2 := by
      cases hk1z : k1 with
      | zero =>
        subst hk1z; simp only [geomSumSpec, Option.some.injEq] at hinv1 hinv2
        rw [hinv1, hinv2]
      | succ m =>
        obtain ⟨dP, hdP⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
        rw [hk1z] at hinv1 hinv2; rw [hdP] at hinv1 hinv2
        simp only [Option.some.injEq] at hinv1 hinv2
        apply DyadPos.add_left_cancel (a := dP)
        rw [← DyadPos.add_assoc, hinv1, hinv2]
    have hr1_lt_r2 : r1.cmp r2 = .lt := by rw [← hr12]; exact DyadPos.cmp_lt_add_right r1 xLen
    have hr2_sub : r2.sub r1 = xLen := by rw [← hr12]; exact DyadPos.add_sub_left r1 xLen
    refine ⟨hr1_lt_r2, hr2_sub, ?_⟩
    rw [hslice_eq, hsp2_eq]; dsimp only
    have hsp_inner : (splitSegsByX (shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX base (r2.scale (-((k1 : Int) * a)))).1) r1).2 =
        shiftSegs ((k1 : Int) * a) ((k1 : Int) * b)
          (sliceSegsX base (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a)))) := by
      rw [splitSegsByX_shiftSegs]; dsimp only; congr 1
      have hsc_add : (r1.scale (-((k1 : Int) * a))).add (xLen.scale (-((k1 : Int) * a))) = r2.scale (-((k1 : Int) * a)) := by
        rw [← DyadPos.scale_add, hr12]
      rw [← hsc_add, (splitSegsByX_slice_eq base _ _).1]
      have hlt_r1_w : (r1.scale (-((k1 : Int) * a))).cmp wc = .lt := by
        have h1 := DyadPos.cmp_lt_le_trans hr1_lt_r2 hr2_le
        have hsc := DyadPos.cmp_scale r1 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
        rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
        rw [hsc]; exact h1
      have hw_rem := (segsOptWidth_splitSegsByX base (r1.scale (-((k1 : Int) * a))) wc hwc).2.1 hlt_r1_w
      have hle_x : (xLen.scale (-((k1 : Int) * a))).cmp (wc.sub (r1.scale (-((k1 : Int) * a)))) ≠ .gt := by
        have hs : (r1.scale (-((k1 : Int) * a))).add (wc.sub (r1.scale (-((k1 : Int) * a)))) = wc := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_r1_w)
        rw [← DyadPos.cmp_add_left (r1.scale (-((k1 : Int) * a))) _ _, hs, hsc_add]
        have hsc := DyadPos.cmp_scale r2 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
        rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
        rw [hsc]; exact hr2_le
      exact (cutPrefixByX_of_le hw_rem hle_x).symm
    cases hk1z : k1 with
    | zero =>
      subst hk1z; simp only [geomSumSpec, Option.some.injEq] at hinv1
      simp only [expandAffineRepeatAux, List.nil_append, hinv1] at hsp_inner ⊢; exact hsp_inner
    | succ m =>
      obtain ⟨dP, hdP⟩ := geomSumSpec_some_of_pos wc a (n := m + 1) (by omega)
      rw [hk1z] at hinv1; rw [hdP] at hinv1; simp only [Option.some.injEq] at hinv1
      have hwdP : segsOptWidth (expandAffineRepeatAux base a b 0 (m + 1)) = some dP := by
        rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hdP]; simp [optScalePos, DyadPos.scale_zero]
      have happ := splitSegsByX_append (expandAffineRepeatAux base a b 0 (m + 1))
        (shiftSegs (((m + 1 : Nat) : Int) * a) (((m + 1 : Nat) : Int) * b) (splitSegsByX base (r2.scale (-(((m + 1 : Nat) : Int) * a)))).1) lo
      rw [hwdP] at happ; dsimp only at happ
      have hgt_lo : lo.cmp dP = .gt := by rw [← hinv1]; exact DyadPos.cmp_gt_add_left dP r1
      have hsub_lo : lo.sub dP = r1 := by rw [← hinv1]; exact DyadPos.add_sub_left dP r1
      rw [hgt_lo, hsub_lo] at happ; rw [hk1z] at hsp_inner; rw [happ]; exact hsp_inner
  · intro hlt_k
    rw [hslice_eq, hsp2_eq]; dsimp only
    obtain ⟨wK2, hwK2⟩ := geomSumSpec_some_of_pos wc a (n := k2) (by omega)
    have hwk2_ar : segsOptWidth (expandAffineRepeatAux base a b 0 k2) = some wK2 := by
      rw [segsOptWidth_expandAffineRepeatAux, hwc]; dsimp only; rw [hwK2]; simp [optScalePos, DyadPos.scale_zero]
    have hlo_le_wK2 : lo.cmp wK2 ≠ .gt := by
      obtain ⟨wK1s, hwK1s⟩ := geomSumSpec_some_of_pos wc a (n := k1 + 1) (by omega)
      have hlo_le_k1s : lo.cmp wK1s ≠ .gt := by
        cases hk1z : k1 with
        | zero =>
          subst hk1z; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv1 hwK1s
          simp only [Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero] at hr1_le hwK1s
          rw [← hinv1, ← hwK1s]; exact hr1_le
        | succ m1 =>
          obtain ⟨d1', hd1'⟩ := geomSumSpec_some_of_pos wc a (n := m1 + 1) (by omega)
          rw [hk1z] at hinv1 hwK1s; rw [hd1'] at hinv1
          rw [show geomSumSpec wc a (m1 + 1 + 1) = optAddPos (geomSumSpec wc a (m1 + 1)) (some (wc.scale (((m1 + 1 : Nat) : Int) * a))) from rfl, hd1'] at hwK1s
          simp only [optAddPos, Option.some.injEq] at hinv1 hwK1s
          rw [← hinv1, ← hwK1s, DyadPos.cmp_add_left, ← hk1z]; exact hr1_le
      exact DyadPos.cmp_le_trans hlo_le_k1s (hgeom_le (k1 + 1) k2 wK1s wK2 (by omega) hwK1s hwK2)
    have happ := splitSegsByX_append (expandAffineRepeatAux base a b 0 k2)
      (shiftSegs ((k2 : Int) * a) ((k2 : Int) * b) (splitSegsByX base (r2.scale (-((k2 : Int) * a)))).1) lo
    rw [hwk2_ar] at happ; dsimp only at happ
    cases hlo_k2 : lo.cmp wK2 with
    | gt => exact absurd hlo_k2 hlo_le_wK2
    | eq =>
      rw [hlo_k2] at happ; rw [happ]; dsimp only
      have hlo_eq_wK2 := (DyadPos.cmp_eq_iff lo wK2).mp hlo_k2
      have hk2_eq : k2 = k1 + 1 := by
        by_cases he : k2 = k1 + 1
        · exact he
        · exfalso
          obtain ⟨wK1s, hwK1s⟩ := geomSumSpec_some_of_pos wc a (n := k1 + 1) (by omega)
          have hlt_w := hgeom_mono (k1 + 1) k2 wK1s wK2 (by omega) hwK1s hwK2
          have hlo_le_k1s : lo.cmp wK1s ≠ .gt := by
            cases hk1z : k1 with
            | zero =>
              subst hk1z; simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv1 hwK1s
              simp only [Int.natCast_zero, Int.zero_mul, DyadPos.scale_zero] at hr1_le hwK1s
              rw [← hinv1, ← hwK1s]; exact hr1_le
            | succ m1 =>
              obtain ⟨d1', hd1'⟩ := geomSumSpec_some_of_pos wc a (n := m1 + 1) (by omega)
              rw [hk1z] at hinv1 hwK1s; rw [hd1'] at hinv1
              rw [show geomSumSpec wc a (m1 + 1 + 1) = optAddPos (geomSumSpec wc a (m1 + 1)) (some (wc.scale (((m1 + 1 : Nat) : Int) * a))) from rfl, hd1'] at hwK1s
              simp only [optAddPos, Option.some.injEq] at hinv1 hwK1s
              rw [← hinv1, ← hwK1s, DyadPos.cmp_add_left, ← hk1z]; exact hr1_le
          have hlt2 := DyadPos.cmp_le_lt_trans hlo_le_k1s hlt_w
          rw [hlo_eq_wK2, DyadPos.cmp_self_eq] at hlt2; cases hlt2
      have hr1_eq : r1 = wc.scale ((k1 : Int) * a) := by
        cases hk1z : k1 with
        | zero =>
          subst hk1z; rw [hk2_eq] at hwK2
          simp only [geomSumSpec, optAddPos, Option.some.injEq] at hinv1 hwK2
          rw [hinv1, hlo_eq_wK2, ← hwK2]
        | succ m1 =>
          obtain ⟨d1', hd1'⟩ := geomSumSpec_some_of_pos wc a (n := m1 + 1) (by omega)
          rw [hk2_eq, hk1z] at hwK2; rw [hk1z] at hinv1; rw [hd1'] at hinv1
          rw [show geomSumSpec wc a (m1 + 1 + 1) = optAddPos (geomSumSpec wc a (m1 + 1)) (some (wc.scale (((m1 + 1 : Nat) : Int) * a))) from rfl, hd1'] at hwK2
          simp only [optAddPos, Option.some.injEq] at hinv1 hwK2
          apply DyadPos.add_left_cancel (a := d1'); rw [hinv1, hlo_eq_wK2, ← hwK2]
      have hge1 : (splitSegsByX base (r1.scale (-((k1 : Int) * a)))).2 = [] := by
        have hsc : r1.scale (-((k1 : Int) * a)) = wc := by
          rw [hr1_eq, DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero]
        rw [hsc]; have := (segsOptWidth_splitSegsByX base wc wc hwc).2.2 (by rw [DyadPos.cmp_self_eq]; intro c; cases c)
        rw [this]
      rw [hge1, show k2 - k1 - 1 = 0 by omega]; simp [shiftSegs, expandAffineRepeatAux]
    | lt =>
      rw [hlo_k2] at happ; rw [happ]; dsimp only
      have hsplit_ar : expandAffineRepeatAux base a b 0 reps =
          expandAffineRepeatAux base a b 0 k2 ++ expandAffineRepeatAux base a b k2 (reps - k2) := by
        conv => lhs; rw [show reps = k2 + (reps - k2) by omega, expandAffineRepeatAux_split]; simp
      have happ_r := splitSegsByX_append (expandAffineRepeatAux base a b 0 k2) (expandAffineRepeatAux base a b k2 (reps - k2)) lo
      rw [hwk2_ar] at happ_r; dsimp only at happ_r; rw [hlo_k2, ← hsplit_ar, hsp1_eq] at happ_r
      have h2eq : (splitSegsByX (expandAffineRepeatAux base a b 0 k2) lo).2 ++ expandAffineRepeatAux base a b k2 (reps - k2) =
          (shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX base (r1.scale (-((k1 : Int) * a)))).2 ++
           shiftSegs (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b) (expandAffineRepeatAux base a b 0 (k2 - k1 - 1))) ++
          expandAffineRepeatAux base a b k2 (reps - k2) := by
        have htmp := congrArg Prod.snd happ_r; dsimp only at htmp
        rw [← htmp, List.append_assoc]; congr 1
        rw [shiftSegs_expandAffineRepeatAux_offset, shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero, Nat.add_zero]
        conv => lhs; rw [show reps - k1 - 1 = (k2 - k1 - 1) + (reps - k2) by omega, expandAffineRepeatAux_split]
        rw [show k1 + 1 + (k2 - k1 - 1) = k2 by omega]
      have hcancel := List.append_cancel_right h2eq
      rw [hcancel]

-- =============================================================================
-- Part 1B: Compressed `sliceRuleByXAux`, `extractSliceXGlobal`, & Symmetric `compSegSLP_sym`
-- =============================================================================

def sliceRuleByXAux (origRules : List SegRule) (spans : List (Option DyadPos × Option DyadPos)) :
    Nat → List SegRule → Nat → Option DyadPos → DyadPos → List SegRule × Nat
  | 0, cur, idx, _, _ => (cur, idx)
  | fuel + 1, cur, idx, xLo, xLen =>
    match spans[idx]? with
    | some (some wTot, _) =>
      match xLo with
      | none =>
        match xLen.cmp wTot with
        | .lt =>
          let (cur1, lIdx, _) := splitRuleByXAux origRules spans (fuel + 1) cur idx xLen
          (cur1, lIdx)
        | _ => (cur, idx)
      | some lo =>
        match (lo.add xLen).cmp wTot with
        | .lt =>
          match origRules[idx]? with
          | some (.single s) =>
            (cur ++ [.single ⟨xLen, s.logSlope⟩], cur.length)
          | some (.geomRun dx0 a s0 b len) =>
            if len = 0 then (cur, idx)
            else
              let (k1, r1, _) := findGeomCopy dx0 dx0 a 0 len lo none
              let (k2, r2, _) := findGeomCopy dx0 dx0 a 0 len (lo.add xLen) none
              if k1 = k2 then
                (cur ++ [.single ⟨xLen, s0 + (k1 : Int) * b⟩], cur.length)
              else
                let n := cur.length
                let leftR : SegRule :=
                  match r1.cmp (dx0.scale ((k1 : Int) * a)) with
                  | .lt => .single ⟨(dx0.scale ((k1 : Int) * a)).sub r1, s0 + (k1 : Int) * b⟩
                  | _ => .empty
                let midR : SegRule :=
                  .geomRun (dx0.scale (((k1 + 1 : Nat) : Int) * a)) a
                           (s0 + ((k1 + 1 : Nat) : Int) * b) b (k2 - k1 - 1)
                let rightR : SegRule := .single ⟨r2, s0 + (k2 : Int) * b⟩
                (cur ++ [leftR, midR, rightR, .cat n (n + 1), .cat (n + 3) (n + 2)], n + 4)
          | some (.shift c da db) =>
            let (cur1, subIdx) := sliceRuleByXAux origRules spans fuel cur c (some (lo.scale (-da))) (xLen.scale (-da))
            (cur1 ++ [.shift subIdx da db], cur1.length)
          | some (.repeat c reps) =>
            if reps = 0 then (cur, idx)
            else
              match spans[c]? with
              | some (some wc, _) =>
                let (k1, r1, _) := findGeomCopy wc wc 0 0 reps lo none
                let (k2, r2, _) := findGeomCopy wc wc 0 0 reps (lo.add xLen) none
                if k1 = k2 then
                  sliceRuleByXAux origRules spans fuel cur c (some r1) xLen
                else
                  let p1 : List SegRule × Nat :=
                    match r1.cmp wc with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel cur c r1
                      (x.1, x.2.2)
                    | _ => (cur ++ [.empty], cur.length)
                  let p2 : List SegRule × Nat :=
                    match r2.cmp wc with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel p1.1 c r2
                      (x.1, x.2.1)
                    | _ => (p1.1, c)
                  let n := p2.1.length
                  (p2.1 ++ [.repeat c (k2 - k1 - 1), .cat p1.2 n, .cat (n + 1) p2.2], n + 2)
              | _ => (cur, idx)
          | some (.affineRepeat c a b reps) =>
            if reps = 0 then (cur, idx)
            else
              match spans[c]? with
              | some (some wc, _) =>
                let (k1, r1, _) := findGeomCopy wc wc a 0 reps lo none
                let (k2, r2, _) := findGeomCopy wc wc a 0 reps (lo.add xLen) none
                if k1 = k2 then
                  let (cur1, subIdx) :=
                    sliceRuleByXAux origRules spans fuel cur c (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a)))
                  (cur1 ++ [.shift subIdx ((k1 : Int) * a) ((k1 : Int) * b)], cur1.length)
                else
                  let p1 : List SegRule × Nat :=
                    match r1.cmp (wc.scale ((k1 : Int) * a)) with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel cur c (r1.scale (-((k1 : Int) * a)))
                      (x.1 ++ [.shift x.2.2 ((k1 : Int) * a) ((k1 : Int) * b)], x.1.length)
                    | _ => (cur ++ [.empty], cur.length)
                  let p2 : List SegRule × Nat :=
                    match r2.cmp (wc.scale ((k2 : Int) * a)) with
                    | .lt =>
                      let x := splitRuleByXAux origRules spans fuel p1.1 c (r2.scale (-((k2 : Int) * a)))
                      (x.1 ++ [.shift x.2.1 ((k2 : Int) * a) ((k2 : Int) * b)], x.1.length)
                    | _ => (p1.1 ++ [.shift c ((k2 : Int) * a) ((k2 : Int) * b)], p1.1.length)
                  let n := p2.1.length
                  (p2.1 ++ [.affineRepeat c a b (k2 - k1 - 1),
                            .shift n (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b),
                            .cat p1.2 (n + 1), .cat (n + 2) p2.2], n + 3)
              | _ => (cur, idx)
          | some (.cat l r) =>
            match spans[l]? with
            | some (none, _) => sliceRuleByXAux origRules spans fuel cur r (some lo) xLen
            | some (some wl, _) =>
              match (lo.add xLen).cmp wl with
              | .lt | .eq => sliceRuleByXAux origRules spans fuel cur l (some lo) xLen
              | .gt =>
                match lo.cmp wl with
                | .gt => sliceRuleByXAux origRules spans fuel cur r (some (lo.sub wl)) xLen
                | .eq =>
                  let (cur1, rL, _) := splitRuleByXAux origRules spans fuel cur r xLen
                  (cur1, rL)
                | .lt =>
                  let (cur1, _, lR) := splitRuleByXAux origRules spans fuel cur l lo
                  let (cur2, rL, _) := splitRuleByXAux origRules spans fuel cur1 r ((lo.add xLen).sub wl)
                  (cur2 ++ [.cat lR rL], cur2.length)
            | _ => (cur, idx)
          | _ => (cur, idx)
        | _ =>
          let (cur1, _, rIdx) := splitRuleByXAux origRules spans (fuel + 1) cur idx lo
          (cur1, rIdx)
    | _ => (cur, idx)

theorem sliceRuleByXAux_spec (origRules : List SegRule) (hwfO : SegRulesWF origRules)
    (fuel : Nat) :
    ∀ (cur : List SegRule) (idx : Nat) (xLo : Option DyadPos) (xLen W : DyadPos),
      (∃ ext, cur = origRules ++ ext) →
      SegRulesWF cur →
      idx < origRules.length →
      idx < fuel →
      segsOptWidth (expandRule origRules idx) = some W →
      (optAddRight xLo xLen).cmp W ≠ .gt →
      let res := sliceRuleByXAux origRules (buildSpans origRules) fuel cur idx xLo xLen
      (∃ ext, res.1 = cur ++ ext) ∧
      SegRulesWF res.1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
      res.2 < res.1.length ∧
      expandRule res.1 res.2 = sliceSegsX (expandRule origRules idx) xLo xLen ∧
      res.1.length ≤ cur.length + 14 * (ruleDepth origRules idx + 1) := by
  have hsp := buildSpans_sound origRules hwfO
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro cur idx xLo xLen W hpre hwfC hi hf hw hle
    have hcur_len : origRules.length ≤ cur.length := by rcases hpre with ⟨ext, rfl⟩; simp
    have hget : origRules[idx]? = some origRules[idx] := List.getElem?_eq_getElem hi
    dsimp only [sliceRuleByXAux]
    rw [hsp.2 idx hi, hw]; dsimp only
    cases xLo with
    | none =>
      dsimp only [optAddRight] at hle ⊢
      cases hcmp : xLen.cmp W with
      | gt => exact absurd hcmp hle
      | eq =>
        dsimp only
        have hxEq : xLen = W := (DyadPos.cmp_eq_iff xLen W).mp hcmp
        have hexp : expandRule cur idx = expandRule origRules idx := by
          rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 idx hi
        refine ⟨⟨[], by simp⟩, hwfC, Nat.le_refl _, by omega, ?_, by omega⟩
        rw [hexp, hxEq, sliceSegsX_full hw]
      | lt =>
        dsimp only
        have hspl := splitRuleByXAux_spec origRules hwfO (fuel + 1) cur idx xLen W hpre hwfC hi hf hw hcmp
        dsimp only at hspl ⊢
        generalize hs : splitRuleByXAux origRules (buildSpans origRules) (fuel + 1) cur idx xLen = res1 at hspl ⊢
        rcases res1 with ⟨cur1, lIdx, rIdx⟩; dsimp only at hspl ⊢
        obtain ⟨hpre1, hwf1, hmax1, hl1, _, hexpL, _, hlen1⟩ := hspl
        refine ⟨hpre1, hwf1, hmax1, hl1, ?_, by omega⟩
        rw [hexpL]; exact (cutPrefixByX_of_le hw hle).symm
    | some lo =>
      dsimp only [optAddRight] at hle ⊢
      cases hEnd : (lo.add xLen).cmp W with
      | gt => exact absurd hEnd hle
      | eq =>
        dsimp only
        have hEndEq : lo.add xLen = W := (DyadPos.cmp_eq_iff _ _).mp hEnd
        have hlt_lo : lo.cmp W = .lt := by rw [← hEndEq]; exact DyadPos.cmp_lt_add_right lo xLen
        have hspl := splitRuleByXAux_spec origRules hwfO (fuel + 1) cur idx lo W hpre hwfC hi hf hw hlt_lo
        dsimp only at hspl ⊢
        generalize hs : splitRuleByXAux origRules (buildSpans origRules) (fuel + 1) cur idx lo = res1 at hspl ⊢
        rcases res1 with ⟨cur1, lIdx, rIdx⟩; dsimp only at hspl ⊢
        obtain ⟨hpre1, hwf1, hmax1, _, hr1, _, hexpR, hlen1⟩ := hspl
        refine ⟨hpre1, hwf1, hmax1, hr1, ?_, by omega⟩
        rw [hexpR]
        have hwR := (segsOptWidth_splitSegsByX (expandRule origRules idx) lo W hw).2.1 hlt_lo
        have hsub : W.sub lo = xLen := by rw [← hEndEq]; exact DyadPos.add_sub_left lo xLen
        rw [hsub] at hwR
        exact (cutPrefixByX_full hwR).symm
      | lt =>
        dsimp only; rw [hget]
        have hrwf := hwfO idx hi
        have hdep := ruleDepth_eq_of_wf hwfO hi
        have hexp := expandRule_eq_of_wf hwfO hi
        have hM_idx : origRules[idx].repsOf ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
          rcases hpre with ⟨ext, rfl⟩
          exact foldl_max_mem (origRules ++ ext) 1 _ (List.mem_append_left ext (List.getElem_mem hi))
        cases hr : origRules[idx]'hi with
        | empty => rw [hr] at hexp; dsimp only at hexp; rw [hexp] at hw; cases hw
        | single s =>
          rw [hr] at hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
          rw [hexp] at hw ⊢
          have hsW : s.dx = W := by simp [segsOptWidth, optAddPos] at hw; exact hw
          subst hsW
          have hwf' : SegRulesWF (cur ++ [SegRule.single ⟨xLen, s.logSlope⟩]) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
          have hmax' : (cur ++ [SegRule.single ⟨xLen, s.logSlope⟩]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur [SegRule.single ⟨xLen, s.logSlope⟩] (fun r hr' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur 1)
          have hg0 : (cur ++ [SegRule.single ⟨xLen, s.logSlope⟩])[cur.length]? = some (.single ⟨xLen, s.logSlope⟩) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨⟨[SegRule.single ⟨xLen, s.logSlope⟩], rfl⟩, hwf', hmax', by simp, ?_, by simp [hdep]⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          have hlt_lo : lo.cmp s.dx = .lt := DyadPos.cmp_lt_trans (DyadPos.cmp_lt_add_right lo xLen) hEnd
          have hlt_x : xLen.cmp (s.dx.sub lo) = .lt := by
            have hs : lo.add (s.dx.sub lo) = s.dx := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_lo)
            rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
          simp only [sliceSegsX, splitSegsByX, hlt_lo, cutPrefixByX, segsOptWidth, optAddPos, hlt_x]
        | geomRun dx0 a s0 b len =>
          rw [hr] at hexp hdep hM_idx; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hM_idx ⊢
          rw [hexp] at hw ⊢
          have hlen_ne : len ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, segsOptWidth] at hw
          simp only [hlen_ne, ↓reduceIte]
          rw [expandGeomRunAux_eq_affineRepeat] at hw ⊢
          have hwtot : geomSumSpec dx0 a len = some W := by
            rw [segsOptWidth_expandAffineRepeatAux] at hw
            simp only [segsOptWidth, optAddPos, Int.natCast_zero, Int.zero_mul] at hw
            cases hg : geomSumSpec dx0 a len with
            | none => rw [hg] at hw; cases hw
            | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
          have htc := sliceSegsX_expandAffineRepeatAux_twoCuts [⟨dx0, s0⟩] a b len dx0 W lo xLen rfl (by omega) hwtot hEnd
          dsimp only at htc ⊢
          generalize hres1 : findGeomCopy dx0 dx0 a 0 len lo none = res1 at htc ⊢
          generalize hres2 : findGeomCopy dx0 dx0 a 0 len (lo.add xLen) none = res2 at htc ⊢
          rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩; dsimp only at htc ⊢
          obtain ⟨hk12, hk2_lt, hr1_le, hr2_le, hsame, hdiff⟩ := htc
          have h1 := foldl_max_ge cur 1
          by_cases heqk : k1 = k2
          · simp only [heqk, ↓reduceIte]
            obtain ⟨hr1_lt_r2, hr2_sub, hslice⟩ := hsame heqk
            let extra : List SegRule := [.single ⟨xLen, s0 + (k2 : Int) * b⟩]
            have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
              have : j = 0 := by simp [extra] at hj; omega
              subst this; trivial)
            have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur extra (fun r hr' => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact h1)
            have hg0 : (cur ++ extra)[cur.length]? = some (.single ⟨xLen, s0 + (k2 : Int) * b⟩) := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
            refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp [hdep]⟩
            rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [hslice, heqk]
            have hlt_r1 : (r1.scale (-((k2 : Int) * a))).cmp dx0 = .lt := by
              have hlt1 := DyadPos.cmp_lt_le_trans hr1_lt_r2 hr2_le
              have hsc := DyadPos.cmp_scale r1 (dx0.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
              rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
              rw [hsc]; exact hlt1
            have hle_x : (xLen.scale (-((k2 : Int) * a))).cmp (dx0.sub (r1.scale (-((k2 : Int) * a)))) ≠ .gt := by
              have hs1 : (r1.scale (-((k2 : Int) * a))).add (dx0.sub (r1.scale (-((k2 : Int) * a)))) = dx0 := by
                rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlt_r1)
              have hs2 : r1.add xLen = r2 := by rw [← hr2_sub, DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hr1_lt_r2)
              rw [← DyadPos.cmp_add_left (r1.scale (-((k2 : Int) * a))) _ _, hs1, ← DyadPos.scale_add, hs2]
              have hsc := DyadPos.cmp_scale r2 (dx0.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
              rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
              rw [hsc]; exact hr2_le
            have hsc_x : (xLen.scale (-((k2 : Int) * a))).scale ((k2 : Int) * a) = xLen := by
              rw [DyadPos.scale_add_exp, show -((k2 : Int) * a) + (k2 : Int) * a = 0 by omega, DyadPos.scale_zero]
            simp only [sliceSegsX, splitSegsByX, hlt_r1, cutPrefixByX, segsOptWidth, optAddPos]
            cases hxc : (xLen.scale (-((k2 : Int) * a))).cmp (dx0.sub (r1.scale (-((k2 : Int) * a)))) with
            | gt => exact absurd hxc hle_x
            | lt =>
              simp only [shiftSegs, List.map_cons, List.map_nil, hsc_x]
            | eq =>
              have heq_x := (DyadPos.cmp_eq_iff _ _).mp hxc
              simp only [shiftSegs, List.map_cons, List.map_nil, ← heq_x, hsc_x]
          · simp only [heqk, ↓reduceIte]
            have hlt_k : k1 < k2 := by omega
            have hslice := hdiff hlt_k
            let n := cur.length
            let leftR : SegRule :=
              match r1.cmp (dx0.scale ((k1 : Int) * a)) with
              | .lt => .single ⟨(dx0.scale ((k1 : Int) * a)).sub r1, s0 + (k1 : Int) * b⟩
              | _ => .empty
            let midR : SegRule :=
              .geomRun (dx0.scale (((k1 + 1 : Nat) : Int) * a)) a
                       (s0 + ((k1 + 1 : Nat) : Int) * b) b (k2 - k1 - 1)
            let rightR : SegRule := .single ⟨r2, s0 + (k2 : Int) * b⟩
            let extra : List SegRule := [leftR, midR, rightR, .cat n (n + 1), .cat (n + 3) (n + 2)]
            have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by simp [extra] at hj; omega) with
                rfl | rfl | rfl | rfl | rfl
              · dsimp only [extra, List.getElem_cons_zero, leftR]; cases r1.cmp (dx0.scale ((k1 : Int) * a)) <;> trivial
              · trivial
              · trivial
              · simp [extra, SegRule.wf, n]
              · simp [extra, SegRule.wf, n])
            have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur extra (fun r hr' => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
                rcases hr' with rfl | rfl | rfl | rfl | rfl
                · dsimp only [leftR]; cases r1.cmp (dx0.scale ((k1 : Int) * a)) <;> exact h1
                · exact Nat.le_trans (show k2 - k1 - 1 ≤ len by omega) hM_idx
                · exact h1
                · exact h1
                · exact h1)
            have hg : ∀ j < 5, (cur ++ extra)[n + j]? = extra[j]? := fun j _ => by
              rw [List.getElem?_append_right (by omega), show n + j - cur.length = j by omega]
            refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp [hdep]⟩
            rw [hslice]
            rw [expandRule_eq_of_getElem? hwf' (hg 4 (by omega))]; dsimp only
            rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega))]; dsimp only
            have h0 : (cur ++ extra)[n]? = some leftR := by
              have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
            have h1g : (cur ++ extra)[n + 1]? = some (SegRule.geomRun (dx0.scale (((k1 + 1 : Nat) : Int) * a)) a
                (s0 + ((k1 + 1 : Nat) : Int) * b) b (k2 - k1 - 1)) := hg 1 (by omega)
            have h2g : (cur ++ extra)[n + 2]? = some (SegRule.single ⟨r2, s0 + (k2 : Int) * b⟩) := hg 2 (by omega)
            rw [expandRule_eq_of_getElem? hwf' h1g, expandRule_eq_of_getElem? hwf' h2g]; dsimp only
            congr 1
            · congr 1
              · have hsc1 : (r1.scale (-((k1 : Int) * a))).cmp dx0 = r1.cmp (dx0.scale ((k1 : Int) * a)) := by
                  have h := DyadPos.cmp_scale r1 (dx0.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
                  rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
                have hleft_eq : leftR = match r1.cmp (dx0.scale ((k1 : Int) * a)) with
                    | .lt => .single ⟨(dx0.scale ((k1 : Int) * a)).sub r1, s0 + (k1 : Int) * b⟩
                    | _ => .empty := rfl
                cases hc1 : r1.cmp (dx0.scale ((k1 : Int) * a)) with
                | gt => exact absurd hc1 hr1_le
                | eq =>
                  rw [hc1] at hleft_eq; dsimp only at hleft_eq
                  rw [hleft_eq] at h0
                  rw [expandRule_eq_of_getElem? hwf' h0]; simp [splitSegsByX, hsc1, hc1, shiftSegs]
                | lt =>
                  rw [hc1] at hleft_eq; dsimp only at hleft_eq
                  rw [hleft_eq] at h0
                  rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
                  simp only [splitSegsByX, hsc1, hc1, shiftSegs, List.map_cons, List.map_nil]
                  congr 1; congr 1
                  have hsub := DyadPos.sub_scale (DyadPos.cmp_flip_lt_gt (by rw [hsc1]; exact hc1)) ((k1 : Int) * a)
                  rw [DyadPos.scale_add_exp, show -((k1 : Int) * a) + (k1 : Int) * a = 0 by omega, DyadPos.scale_zero] at hsub
                  exact hsub
              · rw [expandGeomRunAux_offset, Nat.add_zero, expandGeomRunAux_eq_affineRepeat,
                    shiftSegs_expandAffineRepeatAux_offset, Nat.add_zero]
            · have hsc2 : (r2.scale (-((k2 : Int) * a))).cmp dx0 = r2.cmp (dx0.scale ((k2 : Int) * a)) := by
                have h := DyadPos.cmp_scale r2 (dx0.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
              cases hc2 : r2.cmp (dx0.scale ((k2 : Int) * a)) with
              | gt => exact absurd hc2 hr2_le
              | lt =>
                simp only [splitSegsByX, hsc2, hc2, shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp,
                           show -((k2 : Int) * a) + (k2 : Int) * a = 0 by omega, DyadPos.scale_zero]
              | eq =>
                have hr2_eq := (DyadPos.cmp_eq_iff _ _).mp hc2
                have hsp2 : (splitSegsByX [⟨dx0, s0⟩] (r2.scale (-((k2 : Int) * a)))).1 = [⟨dx0, s0⟩] := by
                  simp only [splitSegsByX, hsc2, hc2]
                rw [hsp2]; simp only [shiftSegs, List.map_cons, List.map_nil, hr2_eq]
        | shift c da db =>
          rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [segsOptWidth_shiftSegs] at hw
          cases hwc : segsOptWidth (expandRule origRules c) with
          | none => rw [hwc] at hw; cases hw
          | some wc =>
            rw [hwc] at hw; simp only [optScalePos, Option.some.injEq] at hw; subst hw
            have hle_c : (optAddRight (some (lo.scale (-da))) (xLen.scale (-da))).cmp wc ≠ .gt := by
              dsimp only [optAddRight]; rw [← DyadPos.scale_add]
              have hsc := DyadPos.cmp_scale (lo.add xLen) (wc.scale da) (-da)
              rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hsc
              rw [hsc]; exact hle
            have hrec := ih cur c (some (lo.scale (-da))) (xLen.scale (-da)) wc hpre hwfC (by omega) (by omega) hwc hle_c
            dsimp only at hrec ⊢
            generalize hsub : sliceRuleByXAux origRules (buildSpans origRules) fuel cur c (some (lo.scale (-da))) (xLen.scale (-da)) = res1 at hrec ⊢
            rcases res1 with ⟨cur1, subIdx⟩; dsimp only at hrec ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hsub_lt, hexpSub, hlen1⟩ := hrec
            let extra : List SegRule := [.shift subIdx da db]
            have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
              have : j = 0 := by simp [extra] at hj; omega
              subst this; simp [extra, SegRule.wf]; omega)
            have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
              foldl_max_append_bound cur1 extra (fun r hr' => by
                simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur1 1)
            have hg0 : (cur1 ++ extra)[cur1.length]? = some (.shift subIdx da db) := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
            refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                    by simp, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
            rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
            rw [expandRule_append_prefix hwf1 extra subIdx hsub_lt, hexpSub]
            exact (sliceSegsX_shiftSegs da db (expandRule origRules c) (some lo) xLen wc hwc hle).symm
        | «repeat» c reps =>
          rw [hr] at hrwf hexp hdep hM_idx; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hM_idx ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule origRules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only
            have hwtot : geomSumSpec wc 0 reps = some W := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
              cases hg : geomSumSpec wc 0 reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
            have htc := sliceSegsX_expandAffineRepeatAux_twoCuts (expandRule origRules c) 0 0 reps wc W lo xLen hwc (by omega) hwtot hEnd
            dsimp only at htc ⊢
            generalize hres1 : findGeomCopy wc wc 0 0 reps lo none = res1 at htc ⊢
            generalize hres2 : findGeomCopy wc wc 0 0 reps (lo.add xLen) none = res2 at htc ⊢
            rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩; dsimp only at htc ⊢
            simp only [Int.mul_zero, Int.neg_zero, DyadPos.scale_zero, shiftSegs_zero] at htc
            obtain ⟨hk12, hk2_lt, hr1_le, hr2_le, hsame, hdiff⟩ := htc
            by_cases heqk : k1 = k2
            · simp only [heqk, ↓reduceIte]
              obtain ⟨hr1_lt_r2, hr2_sub, hslice⟩ := hsame heqk
              have hle_c : (optAddRight (some r1) xLen).cmp wc ≠ .gt := by
                dsimp only [optAddRight]
                have hs : r1.add xLen = r2 := by rw [← hr2_sub, DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hr1_lt_r2)
                rw [hs]; exact hr2_le
              have hrec := ih cur c (some r1) xLen wc hpre hwfC (by omega) (by omega) hwc hle_c
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by rw [hslice]; exact hrec.2.2.2.2.1, ?_⟩
              have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
            · simp only [heqk, ↓reduceIte]
              have hlt_k : k1 < k2 := by omega
              have hslice := hdiff hlt_k
              have hl_spec :
                  let p1 : List SegRule × Nat := match r1.cmp wc with
                            | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c r1; (x.1, x.2.2)
                            | _ => (cur ++ [SegRule.empty], cur.length)
                  (∃ e1, p1.1 = cur ++ e1) ∧ SegRulesWF p1.1 ∧
                  p1.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p1.2 < p1.1.length ∧
                  expandRule p1.1 p1.2 = (splitSegsByX (expandRule origRules c) r1).2 ∧
                  p1.1.length ≤ cur.length + 7 * (ruleDepth origRules c + 1) := by
                cases hc1 : r1.cmp wc with
                | gt => exact absurd hc1 hr1_le
                | lt =>
                  dsimp only
                  have hsp1 := splitRuleByXAux_spec origRules hwfO fuel cur c r1 wc hpre hwfC (by omega) (by omega) hwc hc1
                  exact ⟨hsp1.1, hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.2.1, hsp1.2.2.2.2.2.2.1, hsp1.2.2.2.2.2.2.2⟩
                | eq =>
                  dsimp only
                  have hwf1 : SegRulesWF (cur ++ [SegRule.empty]) := segRulesWF_append_extra hwfC (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; trivial)
                  have hmax1 : (cur ++ [SegRule.empty]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur [SegRule.empty] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur 1)
                  have hg0 : (cur ++ [SegRule.empty])[cur.length]? = some SegRule.empty := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) r1 wc hwc).2.2 (by rw [hc1]; intro h; cases h)
                  refine ⟨⟨[SegRule.empty], rfl⟩, hwf1, hmax1, by simp, ?_, by simp; omega⟩
                  rw [expandRule_eq_of_getElem? hwf1 hg0, hge]
              dsimp only at hl_spec ⊢
              generalize hp1 : (match r1.cmp wc with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c r1; (x.1, x.2.2)
                | _ => (cur ++ [SegRule.empty], cur.length)) = p1 at hl_spec ⊢
              rcases p1 with ⟨cur1, lIdx⟩; dsimp only at hl_spec ⊢
              obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl_lt1, hexpL1, hlen1⟩ := hl_spec
              have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
              have hr_spec :
                  let p2 : List SegRule × Nat := match r2.cmp wc with
                            | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c r2; (x.1, x.2.1)
                            | _ => (cur1, c)
                  (∃ e2, p2.1 = cur1 ++ e2) ∧ SegRulesWF p2.1 ∧
                  p2.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p2.2 < p2.1.length ∧
                  expandRule p2.1 p2.2 = (splitSegsByX (expandRule origRules c) r2).1 ∧
                  p2.1.length ≤ cur1.length + 7 * (ruleDepth origRules c + 1) := by
                cases hc2 : r2.cmp wc with
                | gt => exact absurd hc2 hr2_le
                | lt =>
                  dsimp only
                  have hsp2 := splitRuleByXAux_spec origRules hwfO fuel cur1 c r2 wc hpre1 hwf1 (by omega) (by omega) hwc hc2
                  obtain ⟨a1, a2, a3, a4, _, a6, _, a8⟩ := hsp2
                  exact ⟨a1, a2, a3, a4, a6, a8⟩
                | eq =>
                  dsimp only
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) r2 wc hwc).2.2 (by rw [hc2]; intro h; cases h)
                  have hc_lt1 : c < cur1.length := by rcases hpre1 with ⟨e0, rfl⟩; simp; omega
                  have hexpC1 : expandRule cur1 c = expandRule origRules c := by
                    rcases hpre1 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
                  refine ⟨⟨[], by simp⟩, hwf1, Nat.le_refl _, hc_lt1, ?_, by omega⟩
                  rw [hexpC1, hge]
              dsimp only at hr_spec ⊢
              generalize hp2 : (match r2.cmp wc with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c r2; (x.1, x.2.1)
                | _ => (cur1, c)) = p2 at hr_spec ⊢
              rcases p2 with ⟨cur2, rIdx⟩; dsimp only at hr_spec ⊢
              obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hr_lt2, hexpR2, hlen2⟩ := hr_spec
              have hpre2 : ∃ ext, cur2 = origRules ++ ext := by rcases hpre1 with ⟨e0, rfl⟩; exact ⟨e0 ++ e2, by rw [he2, List.append_assoc]⟩
              have hc_lt2 : c < cur2.length := by rcases hpre2 with ⟨e0, rfl⟩; simp; omega
              have hl_lt2 : lIdx < cur2.length := by rw [he2]; simp; omega
              have hexpL2 : expandRule cur2 lIdx = (splitSegsByX (expandRule origRules c) r1).2 := by
                rw [he2, expandRule_append_prefix hwf1 e2 lIdx hl_lt1, hexpL1]
              have hexpC2 : expandRule cur2 c = expandRule origRules c := by
                rcases hpre2 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
              let n := cur2.length
              let extra : List SegRule := [.repeat c (k2 - k1 - 1), .cat lIdx n, .cat (n + 1) rIdx]
              have hwf' : SegRulesWF (cur2 ++ extra) := segRulesWF_append_extra hwf2 (fun j hj => by
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 by simp [extra] at hj; omega) with rfl | rfl | rfl <;>
                  (simp [extra, SegRule.wf, n]; try omega))
              have hM2 : reps ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := by
                rcases hpre2 with ⟨e0, rfl⟩
                have hm := foldl_max_mem (origRules ++ e0) 1 _ (List.mem_append_left e0 (List.getElem_mem hi))
                rw [hr] at hm; exact hm
              have h1_2 := foldl_max_ge cur2 1
              have hmax' : (cur2 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
                foldl_max_append_bound cur2 extra (fun r hr' => by
                  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rcases hr' with rfl | rfl | rfl
                  · exact Nat.le_trans (show k2 - k1 - 1 ≤ reps by omega) hM2
                  · exact h1_2
                  · exact h1_2)
              have hg : ∀ j < 3, (cur2 ++ extra)[n + j]? = extra[j]? := fun j _ => by
                rw [List.getElem?_append_right (by omega), show n + j - cur2.length = j by omega]
              refine ⟨⟨e1 ++ e2 ++ extra, by simp only [extra, n, he2, he1, List.append_assoc]⟩, hwf',
                      Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_,
                      by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
              rw [hslice]
              rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
              have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
              rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
              rw [expandRule_append_prefix hwf2 extra lIdx hl_lt2, hexpL2,
                  expandRule_append_prefix hwf2 extra c hc_lt2, hexpC2,
                  expandRule_append_prefix hwf2 extra rIdx hr_lt2, hexpR2]
        | affineRepeat c a b reps =>
          rw [hr] at hrwf hexp hdep hM_idx; dsimp only [ruleDepthStep, SegRule.repsOf] at hexp hdep hM_idx ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          have hreps_ne : reps ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, segsOptWidth] at hw
          simp only [hreps_ne, ↓reduceIte]; rw [hsp.2 c (by omega)]
          cases hwc : segsOptWidth (expandRule origRules c) with
          | none => rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; cases hw
          | some wc =>
            dsimp only
            have hwtot : geomSumSpec wc a reps = some W := by
              rw [segsOptWidth_expandAffineRepeatAux, hwc] at hw; simp only [Int.natCast_zero, Int.zero_mul] at hw
              cases hg : geomSumSpec wc a reps with
              | none => rw [hg] at hw; cases hw
              | some d => rw [hg] at hw; simp only [optScalePos, DyadPos.scale_zero, Option.some.injEq] at hw; rw [hw]
            have htc := sliceSegsX_expandAffineRepeatAux_twoCuts (expandRule origRules c) a b reps wc W lo xLen hwc (by omega) hwtot hEnd
            dsimp only at htc ⊢
            generalize hres1 : findGeomCopy wc wc a 0 reps lo none = res1 at htc ⊢
            generalize hres2 : findGeomCopy wc wc a 0 reps (lo.add xLen) none = res2 at htc ⊢
            rcases res1 with ⟨k1, r1, _⟩; rcases res2 with ⟨k2, r2, _⟩; dsimp only at htc ⊢
            obtain ⟨hk12, hk2_lt, hr1_le, hr2_le, hsame, hdiff⟩ := htc
            by_cases heqk : k1 = k2
            · subst heqk; simp only [↓reduceIte]
              obtain ⟨hr1_lt_r2, hr2_sub, hslice⟩ := hsame rfl
              have hle_c : (optAddRight (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a)))).cmp wc ≠ .gt := by
                dsimp only [optAddRight]; rw [← DyadPos.scale_add]
                have hs : r1.add xLen = r2 := by rw [← hr2_sub, DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hr1_lt_r2)
                rw [hs]
                have hsc := DyadPos.cmp_scale r2 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at hsc
                rw [hsc]; exact hr2_le
              have hrec := ih cur c (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a))) wc hpre hwfC (by omega) (by omega) hwc hle_c
              dsimp only at hrec ⊢
              generalize hsub : sliceRuleByXAux origRules (buildSpans origRules) fuel cur c
                  (some (r1.scale (-((k1 : Int) * a)))) (xLen.scale (-((k1 : Int) * a))) = res1 at hrec ⊢
              rcases res1 with ⟨cur1, subIdx⟩; dsimp only at hrec ⊢
              obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hsub_lt, hexpSub, hlen1⟩ := hrec
              let extra : List SegRule := [.shift subIdx ((k1 : Int) * a) ((k1 : Int) * b)]
              have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
                have : j = 0 := by simp [extra] at hj; omega
                subst this; simp [extra, SegRule.wf]; omega)
              have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
                foldl_max_append_bound cur1 extra (fun r hr' => by
                  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur1 1)
              have hg0 : (cur1 ++ extra)[cur1.length]? = some (.shift subIdx ((k1 : Int) * a) ((k1 : Int) * b)) := by
                rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
              refine ⟨⟨e1 ++ extra, by simp only [extra, he1, List.append_assoc]⟩, hwf', Nat.le_trans hmax' hmax1,
                      by simp, ?_, by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
              rw [hslice, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
              rw [expandRule_append_prefix hwf1 extra subIdx hsub_lt, hexpSub]
            · simp only [heqk, ↓reduceIte]
              have hlt_k : k1 < k2 := by omega
              have hslice := hdiff hlt_k
              have hsc1 : (r1.scale (-((k1 : Int) * a))).cmp wc = r1.cmp (wc.scale ((k1 : Int) * a)) := by
                have h := DyadPos.cmp_scale r1 (wc.scale ((k1 : Int) * a)) (-((k1 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k1 : Int) * a + -((k1 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
              have hsc2 : (r2.scale (-((k2 : Int) * a))).cmp wc = r2.cmp (wc.scale ((k2 : Int) * a)) := by
                have h := DyadPos.cmp_scale r2 (wc.scale ((k2 : Int) * a)) (-((k2 : Int) * a))
                rw [DyadPos.scale_add_exp, show (k2 : Int) * a + -((k2 : Int) * a) = 0 by omega, DyadPos.scale_zero] at h; exact h
              have hl_spec :
                  let p1 : List SegRule × Nat := match r1.cmp (wc.scale ((k1 : Int) * a)) with
                            | .lt =>
                              let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c (r1.scale (-((k1 : Int) * a)))
                              (x.1 ++ [SegRule.shift x.2.2 ((k1 : Int) * a) ((k1 : Int) * b)], x.1.length)
                            | _ => (cur ++ [SegRule.empty], cur.length)
                  (∃ e1, p1.1 = cur ++ e1) ∧ SegRulesWF p1.1 ∧
                  p1.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p1.2 < p1.1.length ∧
                  expandRule p1.1 p1.2 = shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX (expandRule origRules c) (r1.scale (-((k1 : Int) * a)))).2 ∧
                  p1.1.length ≤ cur.length + 7 * (ruleDepth origRules c + 1) + 1 := by
                cases hc1 : r1.cmp (wc.scale ((k1 : Int) * a)) with
                | gt => exact absurd hc1 hr1_le
                | lt =>
                  dsimp only
                  have hsp1 := splitRuleByXAux_spec origRules hwfO fuel cur c (r1.scale (-((k1 : Int) * a))) wc hpre hwfC (by omega) (by omega) hwc (by rw [hsc1]; exact hc1)
                  dsimp only at hsp1 ⊢
                  generalize hs1 : splitRuleByXAux origRules (buildSpans origRules) fuel cur c (r1.scale (-((k1 : Int) * a))) = res1 at hsp1 ⊢
                  rcases res1 with ⟨c1, cl1, cr1⟩; dsimp only at hsp1 ⊢
                  obtain ⟨⟨e1, he1⟩, hwf1, hmax1, _, hcr1, _, hexpR1, hlen1⟩ := hsp1
                  have hwf1' : SegRulesWF (c1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)]) := segRulesWF_append_extra hwf1 (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; simp [SegRule.wf]; omega)
                  have hmax1' : (c1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)]).foldl (fun acc r => max acc r.repsOf) 1 ≤ c1.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound c1 [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge c1 1)
                  have hg0 : (c1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)])[c1.length]? = some (SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  refine ⟨⟨e1 ++ [SegRule.shift cr1 ((k1 : Int) * a) ((k1 : Int) * b)], by simp only [he1, List.append_assoc]⟩, hwf1',
                          Nat.le_trans hmax1' hmax1, by simp, ?_, by simp; omega⟩
                  rw [expandRule_eq_of_getElem? hwf1' hg0]; dsimp only
                  rw [expandRule_append_prefix hwf1 _ cr1 hcr1, hexpR1]
                | eq =>
                  dsimp only
                  have hwf1 : SegRulesWF (cur ++ [SegRule.empty]) := segRulesWF_append_extra hwfC (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; trivial)
                  have hmax1 : (cur ++ [SegRule.empty]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur [SegRule.empty] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur 1)
                  have hg0 : (cur ++ [SegRule.empty])[cur.length]? = some SegRule.empty := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) (r1.scale (-((k1 : Int) * a))) wc hwc).2.2
                    (by rw [hsc1, hc1]; intro h; cases h)
                  refine ⟨⟨[SegRule.empty], rfl⟩, hwf1, hmax1, by simp, ?_, by simp⟩
                  rw [expandRule_eq_of_getElem? hwf1 hg0, hge]; rfl
              dsimp only at hl_spec ⊢
              generalize hp1 : (match r1.cmp (wc.scale ((k1 : Int) * a)) with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur c (r1.scale (-((k1 : Int) * a)))
                         (x.1 ++ [SegRule.shift x.2.2 ((k1 : Int) * a) ((k1 : Int) * b)], x.1.length)
                | _ => (cur ++ [SegRule.empty], cur.length)) = p1 at hl_spec ⊢
              rcases p1 with ⟨cur1, lIdx⟩; dsimp only at hl_spec ⊢
              obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl_lt1, hexpL1, hlen1⟩ := hl_spec
              have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
              have hr_spec :
                  let p2 : List SegRule × Nat := match r2.cmp (wc.scale ((k2 : Int) * a)) with
                            | .lt =>
                              let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c (r2.scale (-((k2 : Int) * a)))
                              (x.1 ++ [SegRule.shift x.2.1 ((k2 : Int) * a) ((k2 : Int) * b)], x.1.length)
                            | _ => (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)], cur1.length)
                  (∃ e2, p2.1 = cur1 ++ e2) ∧ SegRulesWF p2.1 ∧
                  p2.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 ∧
                  p2.2 < p2.1.length ∧
                  expandRule p2.1 p2.2 = shiftSegs ((k2 : Int) * a) ((k2 : Int) * b) (splitSegsByX (expandRule origRules c) (r2.scale (-((k2 : Int) * a)))).1 ∧
                  p2.1.length ≤ cur1.length + 7 * (ruleDepth origRules c + 1) + 1 := by
                cases hc2 : r2.cmp (wc.scale ((k2 : Int) * a)) with
                | gt => exact absurd hc2 hr2_le
                | lt =>
                  dsimp only
                  have hsp2 := splitRuleByXAux_spec origRules hwfO fuel cur1 c (r2.scale (-((k2 : Int) * a))) wc hpre1 hwf1 (by omega) (by omega) hwc (by rw [hsc2]; exact hc2)
                  dsimp only at hsp2 ⊢
                  generalize hs2 : splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c (r2.scale (-((k2 : Int) * a))) = res2 at hsp2 ⊢
                  rcases res2 with ⟨c2, cl2, cr2⟩; dsimp only at hsp2 ⊢
                  obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hcl2, _, hexpL2, _, hlen2⟩ := hsp2
                  have hwf2' : SegRulesWF (c2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)]) := segRulesWF_append_extra hwf2 (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; simp [SegRule.wf]; omega)
                  have hmax2' : (c2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)]).foldl (fun acc r => max acc r.repsOf) 1 ≤ c2.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound c2 [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge c2 1)
                  have hg0 : (c2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)])[c2.length]? = some (SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  refine ⟨⟨e2 ++ [SegRule.shift cl2 ((k2 : Int) * a) ((k2 : Int) * b)], by simp only [he2, List.append_assoc]⟩, hwf2',
                          Nat.le_trans hmax2' hmax2, by simp, ?_, by simp; omega⟩
                  rw [expandRule_eq_of_getElem? hwf2' hg0]; dsimp only
                  rw [expandRule_append_prefix hwf2 _ cl2 hcl2, hexpL2]
                | eq =>
                  dsimp only
                  have hc_lt1 : c < cur1.length := by rcases hpre1 with ⟨e0, rfl⟩; simp; omega
                  have hexpC1 : expandRule cur1 c = expandRule origRules c := by
                    rcases hpre1 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
                  have hwf2 : SegRulesWF (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)]) := segRulesWF_append_extra hwf1 (fun j hj => by
                    have : j = 0 := by simp at hj; omega
                    subst this; simp [SegRule.wf]; omega)
                  have hmax2 : (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur1 [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)] (fun r hr' => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact foldl_max_ge cur1 1)
                  have hg0 : (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)])[cur1.length]? = some (SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
                  have hge := (segsOptWidth_splitSegsByX (expandRule origRules c) (r2.scale (-((k2 : Int) * a))) wc hwc).2.2
                    (by rw [hsc2, hc2]; intro h; cases h)
                  refine ⟨⟨[SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)], rfl⟩, hwf2, hmax2, by simp, ?_, by simp⟩
                  rw [expandRule_eq_of_getElem? hwf2 hg0]; dsimp only
                  rw [expandRule_append_prefix hwf1 _ c hc_lt1, hexpC1, hge]
              dsimp only at hr_spec ⊢
              generalize hp2 : (match r2.cmp (wc.scale ((k2 : Int) * a)) with
                | .lt => let x := splitRuleByXAux origRules (buildSpans origRules) fuel cur1 c (r2.scale (-((k2 : Int) * a)))
                         (x.1 ++ [SegRule.shift x.2.1 ((k2 : Int) * a) ((k2 : Int) * b)], x.1.length)
                | _ => (cur1 ++ [SegRule.shift c ((k2 : Int) * a) ((k2 : Int) * b)], cur1.length)) = p2 at hr_spec ⊢
              rcases p2 with ⟨cur2, rIdx⟩; dsimp only at hr_spec ⊢
              obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hr_lt2, hexpR2, hlen2⟩ := hr_spec
              have hpre2 : ∃ ext, cur2 = origRules ++ ext := by rcases hpre1 with ⟨e0, rfl⟩; exact ⟨e0 ++ e2, by rw [he2, List.append_assoc]⟩
              have hc_lt2 : c < cur2.length := by rcases hpre2 with ⟨e0, rfl⟩; simp; omega
              have hl_lt2 : lIdx < cur2.length := by rw [he2]; simp; omega
              have hexpL2 : expandRule cur2 lIdx = shiftSegs ((k1 : Int) * a) ((k1 : Int) * b) (splitSegsByX (expandRule origRules c) (r1.scale (-((k1 : Int) * a)))).2 := by
                rw [he2, expandRule_append_prefix hwf1 e2 lIdx hl_lt1, hexpL1]
              have hexpC2 : expandRule cur2 c = expandRule origRules c := by
                rcases hpre2 with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 c (by omega)
              let n := cur2.length
              let extra : List SegRule :=
                [ .affineRepeat c a b (k2 - k1 - 1),
                  .shift n (((k1 + 1 : Nat) : Int) * a) (((k1 + 1 : Nat) : Int) * b),
                  .cat lIdx (n + 1), .cat (n + 2) rIdx ]
              have hwf' : SegRulesWF (cur2 ++ extra) := segRulesWF_append_extra hwf2 (fun j hj => by
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by simp [extra] at hj; omega) with rfl | rfl | rfl | rfl <;>
                  (simp [extra, SegRule.wf, n]; try omega))
              have hM2 : reps ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 := by
                rcases hpre2 with ⟨e0, rfl⟩
                have hm := foldl_max_mem (origRules ++ e0) 1 _ (List.mem_append_left e0 (List.getElem_mem hi))
                rw [hr] at hm; exact hm
              have h1_2 := foldl_max_ge cur2 1
              have hmax' : (cur2 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
                foldl_max_append_bound cur2 extra (fun r hr' => by
                  simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rcases hr' with rfl | rfl | rfl | rfl
                  · exact Nat.le_trans (show k2 - k1 - 1 ≤ reps by omega) hM2
                  · exact h1_2
                  · exact h1_2
                  · exact h1_2)
              have hg : ∀ j < 4, (cur2 ++ extra)[n + j]? = extra[j]? := fun j _ => by
                rw [List.getElem?_append_right (by omega), show n + j - cur2.length = j by omega]
              refine ⟨⟨e1 ++ e2 ++ extra, by simp only [extra, n, he2, he1, List.append_assoc]⟩, hwf',
                      Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_,
                      by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
              rw [hslice]
              rw [expandRule_eq_of_getElem? hwf' (hg 3 (by omega))]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' (hg 2 (by omega))]; dsimp only
              rw [expandRule_eq_of_getElem? hwf' (hg 1 (by omega))]; dsimp only
              have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
              rw [expandRule_eq_of_getElem? hwf' h0]; dsimp only
              rw [expandRule_append_prefix hwf2 extra lIdx hl_lt2, hexpL2,
                  expandRule_append_prefix hwf2 extra c hc_lt2, hexpC2,
                  expandRule_append_prefix hwf2 extra rIdx hr_lt2, hexpR2]
        | cat l r =>
          rw [hr] at hrwf hexp hdep; dsimp only [ruleDepthStep] at hexp hdep ⊢
          simp only [SegRule.wf] at hrwf; rw [hexp] at hw ⊢
          rw [hsp.2 l (by omega)]
          cases hwl : segsOptWidth (expandRule origRules l) with
          | none =>
            dsimp only
            rw [(segsOptWidth_none_iff _).mp hwl, List.nil_append] at hw ⊢
            have hrec := ih cur r (some lo) xLen W hpre hwfC (by omega) (by omega) hw hle
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
          | some wl =>
            dsimp only
            have hcas := sliceSegsX_append_cases (expandRule origRules l) (expandRule origRules r) wl hwl (some lo) xLen
            dsimp only [optAddRight] at hcas
            cases hEw : (lo.add xLen).cmp wl with
            | lt | eq =>
              rw [hEw] at hcas; dsimp only at hcas ⊢
              have hrec := ih cur l (some lo) xLen wl hpre hwfC (by omega) (by omega) hwl (by dsimp only [optAddRight]; rw [hEw]; intro c; cases c)
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by rw [hcas]; exact hrec.2.2.2.2.1, ?_⟩
              have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
            | gt =>
              rw [hEw] at hcas; dsimp only at hcas ⊢
              rw [segsOptWidth_append, hwl] at hw
              cases hwr : segsOptWidth (expandRule origRules r) with
              | none =>
                exfalso; rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
                rw [hEw] at hEnd; cases hEnd
              | some wr =>
                rw [hwr] at hw; simp only [optAddPos, Option.some.injEq] at hw; subst hw
                cases hlo_wl : lo.cmp wl with
                | gt =>
                  rw [hlo_wl] at hcas; dsimp only at hcas ⊢
                  have hle_r : (optAddRight (some (lo.sub wl)) xLen).cmp wr ≠ .gt := by
                    dsimp only [optAddRight]
                    rw [← DyadPos.add_sub_right hlo_wl, DyadPos.cmp_sub_iff hEw, hEnd]; intro c; cases c
                  have hrec := ih cur r (some (lo.sub wl)) xLen wr hpre hwfC (by omega) (by omega) hwr hle_r
                  refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by rw [hcas]; exact hrec.2.2.2.2.1, ?_⟩
                  have hlen := hrec.2.2.2.2.2; rw [hdep]; omega
                | eq =>
                  rw [hlo_wl] at hcas; dsimp only at hcas ⊢
                  have hlo_eq : lo = wl := (DyadPos.cmp_eq_iff _ _).mp hlo_wl
                  have hlt_x : xLen.cmp wr = .lt := by
                    rw [← DyadPos.cmp_add_left wl xLen wr]; conv => lhs; arg 1; rw [← hlo_eq]
                    exact hEnd
                  have hspR := splitRuleByXAux_spec origRules hwfO fuel cur r xLen wr hpre hwfC (by omega) (by omega) hwr hlt_x
                  dsimp only at hspR ⊢
                  generalize hs : splitRuleByXAux origRules (buildSpans origRules) fuel cur r xLen = res1 at hspR ⊢
                  rcases res1 with ⟨cur1, rL, rR⟩; dsimp only at hspR ⊢
                  obtain ⟨hpre1, hwf1, hmax1, hrL, _, hexpL, _, hlen1⟩ := hspR
                  refine ⟨hpre1, hwf1, hmax1, hrL, ?_, by rw [hdep]; omega⟩
                  rw [hcas, hexpL]; exact (cutPrefixByX_of_le hwr (by rw [hlt_x]; intro c; cases c)).symm
                | lt =>
                  rw [hlo_wl] at hcas; dsimp only at hcas ⊢
                  have hsp1 := splitRuleByXAux_spec origRules hwfO fuel cur l lo wl hpre hwfC (by omega) (by omega) hwl hlo_wl
                  dsimp only at hsp1 ⊢
                  generalize hs1 : splitRuleByXAux origRules (buildSpans origRules) fuel cur l lo = res1 at hsp1 ⊢
                  rcases res1 with ⟨cur1, lL, lR⟩; dsimp only at hsp1 ⊢
                  obtain ⟨⟨e1, he1⟩, hwf1, hmax1, _, hlR, _, hexpLR, hlen1⟩ := hsp1
                  have hpre1 : ∃ ext, cur1 = origRules ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
                  have hlt_r : ((lo.add xLen).sub wl).cmp wr = .lt := by rw [DyadPos.cmp_sub_iff hEw]; exact hEnd
                  have hsp2 := splitRuleByXAux_spec origRules hwfO fuel cur1 r ((lo.add xLen).sub wl) wr hpre1 hwf1 (by omega) (by omega) hwr hlt_r
                  dsimp only at hsp2 ⊢
                  generalize hs2 : splitRuleByXAux origRules (buildSpans origRules) fuel cur1 r ((lo.add xLen).sub wl) = res2 at hsp2 ⊢
                  rcases res2 with ⟨cur2, rL, rR⟩; dsimp only at hsp2 ⊢
                  obtain ⟨⟨e2, he2⟩, hwf2, hmax2, hrL, _, hexpRL, _, hlen2⟩ := hsp2
                  have hlR_lt2 : lR < cur2.length := by rw [he2]; simp; omega
                  let extra : List SegRule := [.cat lR rL]
                  have hwf' : SegRulesWF (cur2 ++ extra) := segRulesWF_append_extra hwf2 (fun j hj => by
                    have : j = 0 := by simp [extra] at hj; omega
                    subst this; simp [extra, SegRule.wf]; omega)
                  have hmax' : (cur2 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur2.foldl (fun acc r => max acc r.repsOf) 1 :=
                    foldl_max_append_bound cur2 extra (fun x hx => by
                      simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact foldl_max_ge cur2 1)
                  have hg0 : (cur2 ++ extra)[cur2.length]? = some (.cat lR rL) := by
                    rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
                  refine ⟨⟨e1 ++ e2 ++ extra, by simp only [extra, he2, he1, List.append_assoc]⟩, hwf',
                          Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_,
                          by simp only [List.length_append, List.length_cons, List.length_nil, hdep]; omega⟩
                  rw [hcas, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
                  rw [expandRule_append_prefix hwf2 extra lR hlR_lt2,
                      he2, expandRule_append_prefix hwf1 e2 lR hlR, hexpLR,
                      ← he2, expandRule_append_prefix hwf2 extra rL hrL, hexpRL]
                  congr 1
                  · have hw1r := (segsOptWidth_splitSegsByX (expandRule origRules l) lo wl hwl).2.1 hlo_wl
                    exact (cutPrefixByX_full hw1r).symm
                  · exact (cutPrefixByX_of_le hwr (by rw [hlt_r]; intro c; cases c)).symm

def extractSliceXGlobal (origRules : List SegRule) (spans : List (Option DyadPos × Option DyadPos))
    (root : Nat) (cur : List SegRule) (xLo : Option DyadPos) (xLen : DyadPos) : List SegRule × Nat :=
  match spans[root]? with
  | some (some wTot, _) =>
    match (optAddRight xLo xLen).cmp wTot with
    | .lt | .eq => sliceRuleByXAux origRules spans origRules.length cur root xLo xLen
    | .gt =>
      match xLo with
      | none =>
        let n := cur.length
        (cur ++ [.single ⟨xLen.sub wTot, 0⟩, .cat root n], n + 1)
      | some lo =>
        match lo.cmp wTot with
        | .lt =>
          let (cur1, _, tailIdx) := splitRuleByXAux origRules spans origRules.length cur root lo
          let n := cur1.length
          (cur1 ++ [.single ⟨(lo.add xLen).sub wTot, 0⟩, .cat tailIdx n], n + 1)
        | _ => (cur ++ [.single ⟨xLen, 0⟩], cur.length)
  | _ => (cur ++ [.single ⟨xLen, 0⟩], cur.length)

theorem extractSliceXGlobal_spec (origRules : List SegRule) (hwfO : SegRulesWF origRules)
    (root : Nat) (hroot : root < origRules.length)
    (cur : List SegRule) (hpre : ∃ ext, cur = origRules ++ ext) (hwfC : SegRulesWF cur)
    (xLo : Option DyadPos) (xLen : DyadPos) :
    let res := extractSliceXGlobal origRules (buildSpans origRules) root cur xLo xLen
    (∃ ext, res.1 = cur ++ ext) ∧
    SegRulesWF res.1 ∧
    res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
    res.2 < res.1.length ∧
    expandRule res.1 res.2 = sliceSegsX (expandRule origRules root) xLo xLen ∧
    res.1.length ≤ cur.length + 14 * (ruleDepth origRules root + 1) := by
  have hsp := buildSpans_sound origRules hwfO
  have h1 := foldl_max_ge cur 1
  dsimp only [extractSliceXGlobal]
  rw [hsp.2 root hroot]
  cases hw : segsOptWidth (expandRule origRules root) with
  | none =>
    dsimp only
    have hnil := (segsOptWidth_none_iff _).mp hw
    have hwf' : SegRulesWF (cur ++ [SegRule.single ⟨xLen, 0⟩]) := segRulesWF_append_extra hwfC (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; trivial)
    have hmax' : (cur ++ [SegRule.single ⟨xLen, 0⟩]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
      foldl_max_append_bound cur [SegRule.single ⟨xLen, 0⟩] (fun r hr' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact h1)
    have hg0 : (cur ++ [SegRule.single ⟨xLen, 0⟩])[cur.length]? = some (SegRule.single ⟨xLen, 0⟩) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]; simp
    refine ⟨⟨[SegRule.single ⟨xLen, 0⟩], rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
    rw [expandRule_eq_of_getElem? hwf' hg0, hnil]
    cases xLo <;> rfl
  | some wTot =>
    dsimp only
    cases hEnd : (optAddRight xLo xLen).cmp wTot with
    | lt | eq =>
      dsimp only
      exact sliceRuleByXAux_spec origRules hwfO origRules.length cur root xLo xLen wTot
        hpre hwfC hroot hroot hw (by rw [hEnd]; intro c; cases c)
    | gt =>
      dsimp only
      cases xLo with
      | none =>
        dsimp only [optAddRight] at hEnd ⊢
        let n := cur.length
        let extra : List SegRule := [.single ⟨xLen.sub wTot, 0⟩, .cat root n]
        have hroot_c : root < cur.length := by rcases hpre with ⟨e0, rfl⟩; simp; omega
        have hexpR : expandRule cur root = expandRule origRules root := by
          rcases hpre with ⟨e0, rfl⟩; exact expandRule_append_prefix hwfO e0 root hroot
        have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
          · trivial
          · simp [extra, SegRule.wf, n]; omega)
        have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound cur extra (fun r hr' => by
            simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl <;> exact h1)
        have hg0 : (cur ++ extra)[n]? = some (.single ⟨xLen.sub wTot, 0⟩) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra, n]
        have hg1 : (cur ++ extra)[n + 1]? = some (.cat root n) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n]
        refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
        rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
        rw [expandRule_append_prefix hwfC extra root hroot_c, hexpR, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
        simp only [sliceSegsX, cutPrefixByX, hw, hEnd]
      | some lo =>
        dsimp only [optAddRight] at hEnd ⊢
        cases hlo : lo.cmp wTot with
        | lt =>
          dsimp only
          have hsp1 := splitRuleByXAux_spec origRules hwfO origRules.length cur root lo wTot hpre hwfC hroot hroot hw hlo
          dsimp only at hsp1 ⊢
          generalize hs1 : splitRuleByXAux origRules (buildSpans origRules) origRules.length cur root lo = res1 at hsp1 ⊢
          rcases res1 with ⟨cur1, _, tailIdx⟩; dsimp only at hsp1 ⊢
          obtain ⟨⟨e1, he1⟩, hwf1, hmax1, _, htail, _, hexpT, hlen1⟩ := hsp1
          let n := cur1.length
          let extra : List SegRule := [.single ⟨(lo.add xLen).sub wTot, 0⟩, .cat tailIdx n]
          have hwf' : SegRulesWF (cur1 ++ extra) := segRulesWF_append_extra hwf1 (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
            · trivial
            · simp [extra, SegRule.wf, n]; omega)
          have hmax' : (cur1 ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur1 extra (fun r hr' => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl <;> exact foldl_max_ge cur1 1)
          have hg0 : (cur1 ++ extra)[n]? = some (.single ⟨(lo.add xLen).sub wTot, 0⟩) := by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra, n]
          have hg1 : (cur1 ++ extra)[n + 1]? = some (.cat tailIdx n) := by rw [List.getElem?_append_right (by omega)]; simp [extra, n]
          refine ⟨⟨e1 ++ extra, by rw [← List.append_assoc, ← he1]⟩, hwf', Nat.le_trans hmax' hmax1,
                  by simp, ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_append_prefix hwf1 extra tailIdx htail, hexpT, expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          have hwT := (segsOptWidth_splitSegsByX (expandRule origRules root) lo wTot hw).2.1 hlo
          have hgt_x : xLen.cmp (wTot.sub lo) = .gt := by
            have hs : lo.add (wTot.sub lo) = wTot := by rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hlo)
            rw [← DyadPos.cmp_add_left lo xLen _, hs]; exact hEnd
          simp only [sliceSegsX, cutPrefixByX, hwT, hgt_x]
          rw [DyadPos.sub_sub_right hlo hgt_x]
        | eq | gt =>
          dsimp only
          have hwf' : SegRulesWF (cur ++ [SegRule.single ⟨xLen, 0⟩]) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp at hj; omega
            subst this; trivial)
          have hmax' : (cur ++ [SegRule.single ⟨xLen, 0⟩]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur [SegRule.single ⟨xLen, 0⟩] (fun r hr' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'; exact h1)
          have hg0 : (cur ++ [SegRule.single ⟨xLen, 0⟩])[cur.length]? = some (SegRule.single ⟨xLen, 0⟩) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨⟨[SegRule.single ⟨xLen, 0⟩], rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          have hge := (segsOptWidth_splitSegsByX (expandRule origRules root) lo wTot hw).2.2 (by rw [hlo]; intro c; cases c)
          simp only [sliceSegsX, hge]; rfl

-- =============================================================================
-- Part 1C: Full Symmetric `SegSLP ∘ SegSLP` Composition (`compSegSLP_sym`)
-- =============================================================================

theorem optScalePos_comp (e1 e2 : Int) (o : Option DyadPos) :
    optScalePos e1 (optScalePos e2 o) = optScalePos (e1 + e2) o := by
  cases o with
  | none => rfl
  | some d => simp only [optScalePos, DyadPos.scale_add_exp]; congr 2; omega

theorem shiftSegs_expandGeomRunAux (da db : Int) (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    shiftSegs da db (expandGeomRunAux dx0 a s0 b j n) =
    expandGeomRunAux (dx0.scale da) a (s0 + db) b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [expandGeomRunAux, shiftSegs, List.map_cons, DyadPos.scale_add_exp]
    congr 1
    · congr 1
      · congr 1; omega
      · omega
    · exact ih (j + 1)

theorem segsOptHeight_of_all_slope (l : List Seg) (sl : Int) :
    ∀ w : DyadPos, segsOptWidth l = some w → (∀ s ∈ l, s.logSlope = sl) →
      segsOptHeight l = some (w.scale sl) := by
  induction l with
  | nil => intro _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w hw hall
    have hs : s.logSlope = sl := hall s (List.Mem.head _)
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      simp only [segsOptHeight, optAddPos, hs]
    | some wr =>
      simp only [segsOptWidth, hwr, optAddPos, Option.some.injEq] at hw; subst hw
      have hhr := ih wr hwr (fun t ht => hall t (List.Mem.tail _ ht))
      simp only [segsOptHeight, hhr, optAddPos, hs, DyadPos.scale_add]

theorem evalPtAux_shiftSegs (da db : Int) (l : List Seg) :
    ∀ (w u : DyadPos), segsOptWidth l = some w → u.cmp (w.scale da) ≠ .gt →
      evalPtAux (shiftSegs da db l) u none = (evalPtAux l (u.scale (-da)) none).scale (da + db) := by
  induction l with
  | nil => intro _ _ hw; simp [segsOptWidth] at hw
  | cons s rest ih =>
    intro w u hw hle
    have hsc_cmp : (u.scale (-da)).cmp s.dx = u.cmp (s.dx.scale da) := by
      have h := DyadPos.cmp_scale u (s.dx.scale da) (-da)
      rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at h; exact h
    cases hwr : segsOptWidth rest with
    | none =>
      have hnil := (segsOptWidth_none_iff rest).mp hwr; subst hnil
      simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw; subst hw
      rw [show shiftSegs da db [s] = [⟨s.dx.scale da, s.logSlope + db⟩] from rfl]
      rw [evalPtAux_head_le ⟨s.dx.scale da, s.logSlope + db⟩ [] u hle,
          evalPtAux_head_le s [] (u.scale (-da)) (by rw [hsc_cmp]; exact hle)]
      dsimp only; rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
    | some wr =>
      simp only [segsOptWidth, hwr, optAddPos, Option.some.injEq] at hw; subst hw
      rw [show shiftSegs da db (s :: rest) = ⟨s.dx.scale da, s.logSlope + db⟩ :: shiftSegs da db rest from rfl]
      cases hc : u.cmp (s.dx.scale da) with
      | lt | eq =>
        rw [evalPtAux_head_le ⟨s.dx.scale da, s.logSlope + db⟩ _ u (by rw [hc]; intro c; cases c),
            evalPtAux_head_le s rest (u.scale (-da)) (by rw [hsc_cmp, hc]; intro c; cases c)]
        dsimp only; rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
      | gt =>
        have hsum1 : (s.dx.scale da).add (u.sub (s.dx.scale da)) = u := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hc
        have hgt2 : (u.scale (-da)).cmp s.dx = .gt := by rw [hsc_cmp]; exact hc
        have hsum2 : s.dx.add ((u.scale (-da)).sub s.dx) = u.scale (-da) := by
          rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel hgt2
        have hle_r : (u.sub (s.dx.scale da)).cmp (wr.scale da) ≠ .gt := by
          rw [DyadPos.cmp_sub_iff hc, ← DyadPos.scale_add]; exact hle
        have hsub_sc : (u.sub (s.dx.scale da)).scale (-da) = (u.scale (-da)).sub s.dx := by
          have hs := DyadPos.sub_scale hc (-da)
          rw [DyadPos.scale_add_exp, show da + -da = 0 by omega, DyadPos.scale_zero] at hs
          exact hs.symm
        conv => lhs; rw [← hsum1]
        conv => rhs; arg 1; rw [← hsum2]
        rw [evalPtAux_head_gt, evalPtAux_head_gt, DyadPos.scale_add]
        congr 1
        · dsimp only; rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
        · rw [ih wr (u.sub (s.dx.scale da)) hwr hle_r, hsub_sc]

theorem segsOptHeight_splitSegsByX (l : List Seg) :
    ∀ xCut : DyadPos, optAddPos (segsOptHeight (splitSegsByX l xCut).1) (segsOptHeight (splitSegsByX l xCut).2) = segsOptHeight l := by
  induction l with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro xCut
    simp only [splitSegsByX]
    cases hc : xCut.cmp s.dx with
    | lt =>
      simp only [segsOptHeight, optAddPos]
      have hsum : xCut.add (s.dx.sub xCut) = s.dx := by
        rw [DyadPos.add_comm]; exact DyadPos.sub_add_cancel (DyadPos.cmp_flip_lt_gt hc)
      cases segsOptHeight rest with
      | none => simp only [← DyadPos.scale_add, hsum]
      | some hr => simp only [← DyadPos.add_assoc, ← DyadPos.scale_add, hsum]
    | eq =>
      simp only [segsOptHeight, optAddPos]
    | gt =>
      have hrec := ih (xCut.sub s.dx)
      dsimp only [segsOptHeight]
      rw [← hrec]
      cases segsOptHeight (splitSegsByX rest (xCut.sub s.dx)).1 <;>
        cases segsOptHeight (splitSegsByX rest (xCut.sub s.dx)).2 <;>
        simp [optAddPos, DyadPos.add_assoc]

theorem evalPtAux_of_gt_width {l : List Seg} {w h u : DyadPos}
    (hw : segsOptWidth l = some w) (hh : segsOptHeight l = some h) (hgt : u.cmp w = .gt) :
    evalPtAux l u none = h.add (u.sub w) := by
  have happ := evalPtAux_append_split l [] u none
  rw [List.append_nil, hw] at happ; dsimp only at happ; rw [hgt, hh] at happ
  exact happ

theorem evalPtAux_sliceSegsX_add_left (l : List Seg) (xLo : Option DyadPos) (h1 h2 y : DyadPos)
    (hy : y.cmp h1 ≠ .gt) :
    evalPtAux (sliceSegsX l xLo (h1.add h2)) y none = evalPtAux (sliceSegsX l xLo h1) y none := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have happ := evalPtAux_append_split (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).1
    (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).2 y none
  rw [evalPtAux_splitSegsByX, hsp] at happ; dsimp only at happ
  rw [segsOptWidth_sliceSegsX] at happ; dsimp only at happ
  cases hc : y.cmp h1 with
  | gt => exact absurd hc hy
  | lt | eq => rw [hc] at happ; exact happ

theorem evalPtAux_sliceSegsX_add_right (l : List Seg) (xLo : Option DyadPos) (h1 h2 hOut1 y : DyadPos)
    (hh1 : segsOptHeight (sliceSegsX l xLo h1) = some hOut1) :
    evalPtAux (sliceSegsX l xLo (h1.add h2)) (h1.add y) none =
    hOut1.add (evalPtAux (sliceSegsX l (optAddPos xLo (some h1)) h2) y none) := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have happ := evalPtAux_append_split (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).1
    (splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1).2 (h1.add y) none
  rw [evalPtAux_splitSegsByX, hsp] at happ; dsimp only at happ
  rw [segsOptWidth_sliceSegsX] at happ; dsimp only at happ
  rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hh1] at happ
  simp only [optAddPos] at happ
  rw [happ, evalPtAux_yAcc_eq _ y (some hOut1)]; rfl

theorem segsOptHeight_sliceSegsX_add (l : List Seg) (xLo : Option DyadPos) (h1 h2 : DyadPos) :
    segsOptHeight (sliceSegsX l xLo (h1.add h2)) =
    optAddPos (segsOptHeight (sliceSegsX l xLo h1)) (segsOptHeight (sliceSegsX l (optAddPos xLo (some h1)) h2)) := by
  have hsp := splitSegsByX_sliceSegsX_add l xLo h1 h2
  have hh := segsOptHeight_splitSegsByX (sliceSegsX l xLo (h1.add h2)) h1
  rw [hsp] at hh; exact hh.symm

theorem binSplit_budget_bound {K KL KR D DL DR B : Nat}
    (hK : 1 ≤ K) (hsum : KL + KR ≤ K) (hDL : DL < D) (hDR : DR < D) (hB : 3 ≤ B) :
    (2 + KL * (5 * DL + B)) + (2 + KR * (5 * DR + B)) + 1 ≤ 2 + K * (5 * D + B) := by
  have h1 : 5 * DL + B + 5 ≤ 5 * D + B := by omega
  have h2 : 5 * DR + B + 5 ≤ 5 * D + B := by omega
  by_cases h0 : KL + KR = 0
  · have hKL : KL = 0 := by omega
    have hKR : KR = 0 := by omega
    subst hKL; subst hKR
    have hM : 3 ≤ 5 * D + B := by omega
    have hKM : 1 * (5 * D + B) ≤ K * (5 * D + B) := Nat.mul_le_mul_right _ hK
    omega
  · have hL : KL * (5 * DL + B) + 5 * KL ≤ KL * (5 * D + B) := by
      calc KL * (5 * DL + B) + 5 * KL = KL * (5 * DL + B + 5) := by rw [Nat.mul_add KL (5 * DL + B) 5, Nat.mul_comm KL 5]
      _ ≤ KL * (5 * D + B) := Nat.mul_le_mul_left KL h1
    have hR : KR * (5 * DR + B) + 5 * KR ≤ KR * (5 * D + B) := by
      calc KR * (5 * DR + B) + 5 * KR = KR * (5 * DR + B + 5) := by rw [Nat.mul_add KR (5 * DR + B) 5, Nat.mul_comm KR 5]
      _ ≤ KR * (5 * D + B) := Nat.mul_le_mul_left KR h2
    have hS : (KL + KR) * (5 * D + B) ≤ K * (5 * D + B) := Nat.mul_le_mul_right _ hsum
    rw [Nat.add_mul] at hS
    omega

/-- Semantic invariant for a single composed slice `outSegs` representing `G1 ∘ L2` on `yLo`. -/
def CompSymSem (G1 : SegSLP) (L2 : List Seg) (yLo : Option DyadPos) (outSegs : List Seg) : Prop :=
  segsOptWidth outSegs = segsOptWidth L2 ∧
  ∀ w2 h2 : DyadPos, segsOptWidth L2 = some w2 → segsOptHeight L2 = some h2 →
    segsOptHeight outSegs = segsOptHeight (sliceSegsX G1.expand yLo h2) ∧
    ∀ u : DyadPos, u.cmp w2 ≠ .gt →
      evalPtAux outSegs u none = evalPtAux (sliceSegsX G1.expand yLo h2) (evalPtAux L2 u none) none

def taskSlopeBreaks (G1 : SegSLP) (L2 : List Seg) (yLo : Option DyadPos) : Nat :=
  match segsOptHeight L2 with
  | none => 0
  | some h2 => countSlopeChanges (sliceSegsX G1.expand yLo h2)

theorem compSymSem_nil (G1 : SegSLP) (yLo : Option DyadPos) :
    CompSymSem G1 [] yLo [] :=
  ⟨rfl, fun _ _ hw => by simp [segsOptWidth] at hw⟩

theorem compSymSem_const_slope (G1 : SegSLP) (L2 : List Seg) (yLo : Option DyadPos) (s : Int)
    (hconst : ∀ h2, segsOptHeight L2 = some h2 → ∀ seg ∈ sliceSegsX G1.expand yLo h2, seg.logSlope = s) :
    CompSymSem G1 L2 yLo (shiftSegs 0 s L2) := by
  refine ⟨by rw [segsOptWidth_shiftSegs]; cases segsOptWidth L2 <;> simp [optScalePos, DyadPos.scale_zero], ?_⟩
  intro w2 h2 hw2 hh2
  have hall := hconst h2 hh2
  refine ⟨?_, ?_⟩
  · rw [segsOptHeight_shiftSegs, hh2, segsOptHeight_of_all_slope _ s h2 (segsOptWidth_sliceSegsX _ _ _) hall]
    simp [optScalePos]
  · intro u hu
    rw [evalPtAux_shiftSegs 0 s L2 w2 u hw2 (by rw [DyadPos.scale_zero]; exact hu)]
    simp only [Int.neg_zero, Int.zero_add, DyadPos.scale_zero]
    have hle_h := evalPtAux_le_height L2 w2 h2 u hw2 hh2 hu
    exact (evalPtAux_of_all_slope (sliceSegsX G1.expand yLo h2) s h2 (evalPtAux L2 u none)
      (segsOptWidth_sliceSegsX _ _ _) hall hle_h).symm

theorem compSymSem_single (G1 : SegSLP) (dx : DyadPos) (sl : Int) (yLo : Option DyadPos) :
    CompSymSem G1 [⟨dx, sl⟩] yLo (shiftSegs (-sl) sl (sliceSegsX G1.expand yLo (dx.scale sl))) := by
  refine ⟨?_, ?_⟩
  · rw [segsOptWidth_shiftSegs, segsOptWidth_sliceSegsX]
    simp only [segsOptWidth, optAddPos, optScalePos, DyadPos.scale_add_exp,
               show sl + -sl = 0 by omega, DyadPos.scale_zero]
  · intro w2 h2 hw2 hh2
    simp only [segsOptWidth, optAddPos, Option.some.injEq] at hw2; subst hw2
    simp only [segsOptHeight, optAddPos, Option.some.injEq] at hh2; subst hh2
    refine ⟨?_, ?_⟩
    · rw [segsOptHeight_shiftSegs, show -sl + sl = 0 by omega]
      cases segsOptHeight (sliceSegsX G1.expand yLo (dx.scale sl)) <;> simp [optScalePos, DyadPos.scale_zero]
    · intro u hu
      have hsc_w : (dx.scale sl).scale (-sl) = dx := by
        rw [DyadPos.scale_add_exp, show sl + -sl = 0 by omega, DyadPos.scale_zero]
      rw [evalPtAux_shiftSegs (-sl) sl _ (dx.scale sl) u (segsOptWidth_sliceSegsX _ _ _) (by rw [hsc_w]; exact hu)]
      rw [evalPtAux_head_le ⟨dx, sl⟩ [] u hu]
      simp only [Int.neg_neg, show -sl + sl = 0 by omega, DyadPos.scale_zero]

theorem compSymSem_append (G1 : SegSLP) (La Lb outA outB : List Seg) (yLo : Option DyadPos)
    (hA : CompSymSem G1 La yLo outA)
    (hB : CompSymSem G1 Lb (optAddPos yLo (segsOptHeight La)) outB) :
    CompSymSem G1 (La ++ Lb) yLo (outA ++ outB) := by
  refine ⟨by rw [segsOptWidth_append, segsOptWidth_append, hA.1, hB.1], ?_⟩
  intro w2 h2 hw2 hh2
  cases hwa : segsOptWidth La with
  | none =>
    have hna := (segsOptWidth_none_iff La).mp hwa; subst hna
    have hnoa : outA = [] := (segsOptWidth_none_iff outA).mp (by rw [hA.1, hwa])
    subst hnoa
    simp only [segsOptHeight, optAddPos_none_right] at hB
    simp only [List.nil_append] at hw2 hh2 ⊢
    exact hB.2 w2 h2 hw2 hh2
  | some wa =>
    have hnea : La ≠ [] := fun h => by rw [h] at hwa; cases hwa
    obtain ⟨ha, hha⟩ := segsOptHeight_some_of_ne_nil hnea
    cases hwb : segsOptWidth Lb with
    | none =>
      have hnb := (segsOptWidth_none_iff Lb).mp hwb; subst hnb
      have hnob : outB = [] := (segsOptWidth_none_iff outB).mp (by rw [hB.1, hwb])
      subst hnob
      simp only [List.append_nil] at hw2 hh2 ⊢
      exact hA.2 w2 h2 hw2 hh2
    | some wb =>
      have hneb : Lb ≠ [] := fun h => by rw [h] at hwb; cases hwb
      obtain ⟨hb, hhb⟩ := segsOptHeight_some_of_ne_nil hneb
      rw [segsOptWidth_append, hwa, hwb] at hw2; simp only [optAddPos, Option.some.injEq] at hw2; subst hw2
      rw [segsOptHeight_append, hha, hhb] at hh2; simp only [optAddPos, Option.some.injEq] at hh2; subst hh2
      rw [hha] at hB
      obtain ⟨hhOutA, hevA⟩ := hA.2 wa ha hwa hha
      obtain ⟨hhOutB, hevB⟩ := hB.2 wb hb hwb hhb
      refine ⟨?_, ?_⟩
      · rw [segsOptHeight_append, hhOutA, hhOutB, segsOptHeight_sliceSegsX_add]
      · intro u hu
        have hwoA : segsOptWidth outA = some wa := by rw [hA.1, hwa]
        have happ_out := evalPtAux_append_split outA outB u none
        have happ_in := evalPtAux_append_split La Lb u none
        rw [hwoA] at happ_out; rw [hwa] at happ_in; dsimp only at happ_out happ_in
        cases hc : u.cmp wa with
        | lt | eq =>
          have hle_a : u.cmp wa ≠ .gt := by rw [hc]; intro c; cases c
          rw [hc] at happ_out happ_in; rw [happ_out, happ_in]
          rw [hevA u hle_a]
          exact (evalPtAux_sliceSegsX_add_left G1.expand yLo ha hb (evalPtAux La u none)
            (evalPtAux_le_height La wa ha u hwa hha hle_a)).symm
        | gt =>
          have hle_b : (u.sub wa).cmp wb ≠ .gt := by rw [DyadPos.cmp_sub_iff hc]; exact hu
          obtain ⟨hOutA, hhOA⟩ := segsOptHeight_some_of_ne_nil (sliceSegsX_ne_nil G1.expand yLo ha)
          rw [hc, hhOutA, hhOA] at happ_out; rw [hc, hha] at happ_in
          simp only [optAddPos] at happ_out happ_in
          rw [happ_out, happ_in, evalPtAux_yAcc_eq outB _ (some hOutA), evalPtAux_yAcc_eq Lb _ (some ha)]
          rw [hevB (u.sub wa) hle_b]
          exact (evalPtAux_sliceSegsX_add_right G1.expand yLo ha hb hOutA (evalPtAux Lb (u.sub wa) none) hhOA).symm

theorem taskSlopeBreaks_append_le (G1 : SegSLP) (La Lb : List Seg) (yLo : Option DyadPos) :
    taskSlopeBreaks G1 La yLo + taskSlopeBreaks G1 Lb (optAddPos yLo (segsOptHeight La)) ≤
    taskSlopeBreaks G1 (La ++ Lb) yLo := by
  unfold taskSlopeBreaks
  cases hha : segsOptHeight La with
  | none =>
    have hna := (segsOptHeight_none_iff La).mp hha; subst hna
    simp [optAddPos_none_right]
  | some ha =>
    cases hhb : segsOptHeight Lb with
    | none =>
      have hnb := (segsOptHeight_none_iff Lb).mp hhb; subst hnb
      simp [hha]
    | some hb =>
      rw [segsOptHeight_append, hha, hhb]; dsimp only [optAddPos]
      exact countSlopeChanges_sliceSegsX_add_le G1.expand yLo ha hb

inductive SymTask where
  | rule (idx2 : Nat) (da2 db2 : Int)
  | geomRange (dx0 : DyadPos) (a s0 b da2 db2 : Int) (jStart cnt : Nat)
  | repRange (c2 : Nat) (da2 db2 : Int) (cnt : Nat)
  | affRepRange (c2 : Nat) (a b da2 db2 : Int) (jStart cnt : Nat)

def SymTask.depth (rules2 : List SegRule) : SymTask → Nat
  | .rule idx2 _ _ => symTreeDepth rules2 idx2
  | .geomRange _ _ _ _ _ _ _ cnt => ceilLog2 cnt
  | .repRange c2 _ _ cnt => ceilLog2 cnt + 1 + symTreeDepth rules2 c2
  | .affRepRange c2 _ _ _ _ _ cnt => ceilLog2 cnt + 1 + symTreeDepth rules2 c2

def SymTask.expand (rules2 : List SegRule) : SymTask → List Seg
  | .rule idx2 da2 db2 => shiftSegs da2 db2 (expandRule rules2 idx2)
  | .geomRange dx0 a s0 b da2 db2 jStart cnt => shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart cnt)
  | .repRange c2 da2 db2 cnt => shiftSegs da2 db2 (expandAffineRepeatAux (expandRule rules2 c2) 0 0 0 cnt)
  | .affRepRange c2 a b da2 db2 jStart cnt => shiftSegs da2 db2 (expandAffineRepeatAux (expandRule rules2 c2) a b jStart cnt)

def SymTask.optHeight (spans2 : List SegSpan) : SymTask → Option DyadPos
  | .rule idx2 da2 db2 =>
    match spans2[idx2]? with
    | some (_, h) => optScalePos (da2 + db2) h
    | none => none
  | .geomRange dx0 a s0 b da2 db2 jStart cnt =>
    geomSumSpec (dx0.scale (s0 + da2 + db2 + (jStart : Int) * (a + b))) (a + b) cnt
  | .repRange c2 da2 db2 cnt =>
    match spans2[c2]? with
    | some (_, some hc) => geomSumSpec (hc.scale (da2 + db2)) 0 cnt
    | _ => none
  | .affRepRange c2 a b da2 db2 jStart cnt =>
    match spans2[c2]? with
    | some (_, some hc) => geomSumSpec (hc.scale (da2 + db2 + (jStart : Int) * (a + b))) (a + b) cnt
    | _ => none

def SymTask.wf (rules2 : List SegRule) (maxR : Nat) : SymTask → Prop
  | .rule idx2 _ _ => idx2 < rules2.length
  | .geomRange _ _ _ _ _ _ _ cnt => cnt ≤ maxR
  | .repRange c2 _ _ cnt => c2 < rules2.length ∧ cnt ≤ maxR
  | .affRepRange c2 _ _ _ _ _ cnt => c2 < rules2.length ∧ cnt ≤ maxR

theorem SymTask.optHeight_sound (G2 : SegSLP) (task : SymTask) (hwf : task.wf G2.rules G2.maxReps) :
    task.optHeight (buildSpans G2.rules) = segsOptHeight (task.expand G2.rules) := by
  have hsp := buildSpans_sound G2.rules G2.wf
  cases task with
  | rule idx2 da2 db2 =>
    simp only [SymTask.optHeight, SymTask.expand, hsp.2 idx2 hwf, segsOptHeight_shiftSegs]
  | geomRange dx0 a s0 b da2 db2 jStart cnt =>
    simp only [SymTask.optHeight, SymTask.expand, segsOptHeight_shiftSegs,
               expandGeomRunAux_eq_affineRepeat, segsOptHeight_expandAffineRepeatAux,
               segsOptHeight, optAddPos]
    rw [geomSumSpec_scale, geomSumSpec_scale, optScalePos_comp, optScalePos_comp]
    congr 1; omega
  | repRange c2 da2 db2 cnt =>
    simp only [SymTask.optHeight, SymTask.expand, hsp.2 c2 hwf.1, segsOptHeight_shiftSegs,
               segsOptHeight_expandAffineRepeatAux, Int.add_zero, Int.mul_zero]
    cases segsOptHeight (expandRule G2.rules c2) with
    | none => rfl
    | some hc =>
      dsimp only
      rw [geomSumSpec_scale, optScalePos_comp, Int.add_zero]
  | affRepRange c2 a b da2 db2 jStart cnt =>
    simp only [SymTask.optHeight, SymTask.expand, hsp.2 c2 hwf.1, segsOptHeight_shiftSegs,
               segsOptHeight_expandAffineRepeatAux]
    cases segsOptHeight (expandRule G2.rules c2) with
    | none => rfl
    | some hc =>
      dsimp only
      rw [geomSumSpec_scale, optScalePos_comp]

def compSymAux (G1 G2 : SegSLP) (spans1 spans2 : List SegSpan) (tags1 : List SlopeTag) :
    Nat → List SegRule → SymTask → Option DyadPos → List SegRule × Nat
  | 0, cur, _, _ => (cur, 0)
  | fuel + 1, cur, task, yLo =>
    match task.optHeight spans2 with
    | none => (cur ++ [SegRule.empty], cur.length)
    | some hCur =>
      match queryConstSlopeGlobal G1 spans1 tags1 yLo hCur with
      | some s =>
        match task with
        | .rule idx2 da2 db2 =>
          (cur ++ [SegRule.shift (G1.size + idx2) da2 (db2 + s)], cur.length)
        | .geomRange dx0 a s0 b da2 db2 jStart cnt =>
          (cur ++ [SegRule.geomRun (dx0.scale (da2 + (jStart : Int) * a)) a
                                   (s0 + db2 + (jStart : Int) * b + s) b cnt], cur.length)
        | .repRange c2 da2 db2 cnt =>
          let n := cur.length
          (cur ++ [SegRule.repeat (G1.size + c2) cnt, SegRule.shift n da2 (db2 + s)], n + 1)
        | .affRepRange c2 a b da2 db2 jStart cnt =>
          let n := cur.length
          (cur ++ [SegRule.affineRepeat (G1.size + c2) a b cnt,
                   SegRule.shift n (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)], n + 1)
      | none =>
        match task with
        | .rule idx2 da2 db2 =>
          match G2.rules[idx2]? with
          | some (.single seg) =>
            let sl := seg.logSlope + db2
            let p := extractSliceXGlobal G1.rules spans1 G1.root cur yLo hCur
            (p.1 ++ [SegRule.shift p.2 (-sl) sl], p.1.length)
          | some (.geomRun dx0 a s0 b len) =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.geomRange dx0 a s0 b da2 db2 0 len) yLo
          | some (.shift c da' db') =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.rule c (da2 + da') (db2 + db')) yLo
          | some (.repeat c reps) =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.repRange c da2 db2 reps) yLo
          | some (.affineRepeat c a b reps) =>
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.affRepRange c a b da2 db2 0 reps) yLo
          | some (.cat l r) =>
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.rule l da2 db2) yLo
            let yMid := optAddPos yLo ((SymTask.rule l da2 db2).optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 (.rule r da2 db2) yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)
          | _ => (cur ++ [SegRule.empty], cur.length)
        | .geomRange dx0 a s0 b da2 db2 jStart cnt =>
          if cnt = 0 then (cur ++ [SegRule.empty], cur.length)
          else if cnt = 1 then
            let sl := s0 + db2 + (jStart : Int) * b
            let p := extractSliceXGlobal G1.rules spans1 G1.root cur yLo hCur
            (p.1 ++ [SegRule.shift p.2 (-sl) sl], p.1.length)
          else
            let mid := cnt / 2
            let rem := cnt - mid
            let tL := SymTask.geomRange dx0 a s0 b da2 db2 jStart mid
            let tR := SymTask.geomRange dx0 a s0 b da2 db2 (jStart + mid) rem
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur tL yLo
            let yMid := optAddPos yLo (tL.optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 tR yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)
        | .repRange c2 da2 db2 cnt =>
          if cnt = 0 then (cur ++ [SegRule.empty], cur.length)
          else if cnt = 1 then
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur (.rule c2 da2 db2) yLo
          else
            let mid := cnt / 2
            let rem := cnt - mid
            let tL := SymTask.repRange c2 da2 db2 mid
            let tR := SymTask.repRange c2 da2 db2 rem
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur tL yLo
            let yMid := optAddPos yLo (tL.optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 tR yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)
        | .affRepRange c2 a b da2 db2 jStart cnt =>
          if cnt = 0 then (cur ++ [SegRule.empty], cur.length)
          else if cnt = 1 then
            compSymAux G1 G2 spans1 spans2 tags1 fuel cur
              (.rule c2 (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b)) yLo
          else
            let mid := cnt / 2
            let rem := cnt - mid
            let tL := SymTask.affRepRange c2 a b da2 db2 jStart mid
            let tR := SymTask.affRepRange c2 a b da2 db2 (jStart + mid) rem
            let pL := compSymAux G1 G2 spans1 spans2 tags1 fuel cur tL yLo
            let yMid := optAddPos yLo (tL.optHeight spans2)
            let pR := compSymAux G1 G2 spans1 spans2 tags1 fuel pL.1 tR yMid
            (pR.1 ++ [SegRule.cat pL.2 pR.2], pR.1.length)

-- Modular helper for single-segment leaf emission in `compSymAux_spec`:
private theorem compSym_leaf_step (G1 : SegSLP) (cur : List SegRule) (hwfC : SegRulesWF cur)
    (hpre1 : ∃ ext, cur = G1.rules ++ ext) (yLo : Option DyadPos) (dx : DyadPos) (sl : Int)
    (D : Nat) (hK : 1 ≤ countSlopeChanges (sliceSegsX G1.expand yLo (dx.scale sl))) :
    let p := extractSliceXGlobal G1.rules (buildSpans G1.rules) G1.root cur yLo (dx.scale sl)
    let cur' := p.1 ++ [SegRule.shift p.2 (-sl) sl]
    (∃ ext, cur' = cur ++ ext) ∧
    SegRulesWF cur' ∧
    cur'.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
    p.1.length < cur'.length ∧
    CompSymSem G1 [⟨dx, sl⟩] yLo (expandRule cur' p.1.length) ∧
    cur'.length ≤ cur.length + 2 + countSlopeChanges (sliceSegsX G1.expand yLo (dx.scale sl)) *
      (5 * D + (14 * (G1.dagDepth + 1) + 1)) := by
  have hex := extractSliceXGlobal_spec G1.rules G1.wf G1.root G1.hroot cur hpre1 hwfC yLo (dx.scale sl)
  dsimp only at hex ⊢
  generalize hp : extractSliceXGlobal G1.rules (buildSpans G1.rules) G1.root cur yLo (dx.scale sl) = p at hex ⊢
  rcases p with ⟨cur1, slIdx⟩; dsimp only at hex ⊢
  obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hsl_lt, hexpSl, hlen1⟩ := hex
  have hwf' : SegRulesWF (cur1 ++ [SegRule.shift slIdx (-sl) sl]) := segRulesWF_append_extra hwf1 (fun j hj => by
    have : j = 0 := by simp at hj; omega
    subst this; simp [SegRule.wf]; omega)
  have hmax' : (cur1 ++ [SegRule.shift slIdx (-sl) sl]).foldl (fun acc r => max acc r.repsOf) 1 ≤
      cur1.foldl (fun acc r => max acc r.repsOf) 1 :=
    foldl_max_append_bound cur1 [SegRule.shift slIdx (-sl) sl] (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact foldl_max_ge cur1 1)
  have hg0 : (cur1 ++ [SegRule.shift slIdx (-sl) sl])[cur1.length]? = some (SegRule.shift slIdx (-sl) sl) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  refine ⟨⟨e1 ++ [SegRule.shift slIdx (-sl) sl], by simp only [he1, List.append_assoc]⟩, hwf',
          Nat.le_trans hmax' hmax1, by simp, ?_, ?_⟩
  · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
    rw [expandRule_append_prefix hwf1 _ slIdx hsl_lt, hexpSl]
    exact compSymSem_single G1 dx sl yLo
  · have hmul : 1 * (5 * D + (14 * (G1.dagDepth + 1) + 1)) ≤
        countSlopeChanges (sliceSegsX G1.expand yLo (dx.scale sl)) * (5 * D + (14 * (G1.dagDepth + 1) + 1)) :=
      Nat.mul_le_mul_right _ hK
    have hdep_eq : ruleDepth G1.rules G1.root = G1.dagDepth := rfl
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

-- Modular helper for binary-split / `.cat` combination in `compSymAux_spec`:
private theorem compSym_cat_step (G1 : SegSLP) (cur cur1 cur2 : List SegRule) (outL outR : Nat)
    (La Lb : List Seg) (yLo : Option DyadPos) (D DL DR : Nat)
    (hDL : DL < D) (hDR : DR < D) (hK : 1 ≤ taskSlopeBreaks G1 (La ++ Lb) yLo)
    (he1 : ∃ e1, cur1 = cur ++ e1) (hwf1 : SegRulesWF cur1)
    (hmax1 : cur1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1)
    (hl1 : outL < cur1.length) (hsemL : CompSymSem G1 La yLo (expandRule cur1 outL))
    (hlen1 : cur1.length ≤ cur.length + 2 + taskSlopeBreaks G1 La yLo * (5 * DL + (14 * (G1.dagDepth + 1) + 1)))
    (he2 : ∃ e2, cur2 = cur1 ++ e2) (hwf2 : SegRulesWF cur2)
    (hmax2 : cur2.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur1.foldl (fun acc r => max acc r.repsOf) 1)
    (hr2 : outR < cur2.length) (hsemR : CompSymSem G1 Lb (optAddPos yLo (segsOptHeight La)) (expandRule cur2 outR))
    (hlen2 : cur2.length ≤ cur1.length + 2 + taskSlopeBreaks G1 Lb (optAddPos yLo (segsOptHeight La)) * (5 * DR + (14 * (G1.dagDepth + 1) + 1))) :
    let cur' := cur2 ++ [SegRule.cat outL outR]
    (∃ ext, cur' = cur ++ ext) ∧
    SegRulesWF cur' ∧
    cur'.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
    cur2.length < cur'.length ∧
    CompSymSem G1 (La ++ Lb) yLo (expandRule cur' cur2.length) ∧
    cur'.length ≤ cur.length + 2 + taskSlopeBreaks G1 (La ++ Lb) yLo * (5 * D + (14 * (G1.dagDepth + 1) + 1)) := by
  rcases he1 with ⟨e1, rfl⟩; rcases he2 with ⟨e2, rfl⟩
  have hl2 : outL < (cur ++ e1 ++ e2).length := by simp only [List.length_append] at hl1 ⊢; omega
  have hwf' : SegRulesWF (cur ++ e1 ++ e2 ++ [SegRule.cat outL outR]) := segRulesWF_append_extra hwf2 (fun j hj => by
    have : j = 0 := by simp at hj; omega
    subst this; simp only [List.getElem_cons_zero, SegRule.wf]; simp only [List.length_append] at hl1 hr2 ⊢; omega)
  have hmax' : (cur ++ e1 ++ e2 ++ [SegRule.cat outL outR]).foldl (fun acc r => max acc r.repsOf) 1 ≤
      (cur ++ e1 ++ e2).foldl (fun acc r => max acc r.repsOf) 1 :=
    foldl_max_append_bound (cur ++ e1 ++ e2) [SegRule.cat outL outR] (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact foldl_max_ge _ 1)
  have hg0 : (cur ++ e1 ++ e2 ++ [SegRule.cat outL outR])[(cur ++ e1 ++ e2).length]? = some (SegRule.cat outL outR) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  refine ⟨⟨e1 ++ e2 ++ [SegRule.cat outL outR], by simp only [List.append_assoc]⟩, hwf',
          Nat.le_trans hmax' (Nat.le_trans hmax2 hmax1), by simp, ?_, ?_⟩
  · rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
    rw [expandRule_append_prefix hwf2 _ outL hl2, expandRule_append_prefix hwf1 e2 outL hl1,
        expandRule_append_prefix hwf2 _ outR hr2]
    exact compSymSem_append G1 La Lb _ _ yLo hsemL hsemR
  · have hsum := taskSlopeBreaks_append_le G1 La Lb yLo
    have hbud := binSplit_budget_bound hK hsum hDL hDR (show 3 ≤ 14 * (G1.dagDepth + 1) + 1 by omega)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 hlen2 ⊢
    omega

theorem compSymAux_spec (G1 G2 : SegSLP) (fuel : Nat) :
    ∀ (cur : List SegRule) (task : SymTask) (yLo : Option DyadPos),
      (∃ ext, cur = (G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)) ++ ext) →
      SegRulesWF cur →
      task.wf G2.rules G2.maxReps →
      task.depth G2.rules < fuel →
      let res := compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur task yLo
      (∃ ext, res.1 = cur ++ ext) ∧
      SegRulesWF res.1 ∧
      res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 ∧
      res.2 < res.1.length ∧
      CompSymSem G1 (task.expand G2.rules) yLo (expandRule res.1 res.2) ∧
      res.1.length ≤ cur.length + 2 +
        taskSlopeBreaks G1 (task.expand G2.rules) yLo * (5 * task.depth G2.rules + (14 * (G1.dagDepth + 1) + 1)) := by
  let comb0 := G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)
  have hwf0 : SegRulesWF comb0 := segRulesWF_append_shifted G1.wf G2.wf
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro cur task yLo hpre hwfC htwf hf
    have hpre1 : ∃ ext, cur = G1.rules ++ ext := by
      rcases hpre with ⟨ext, rfl⟩
      exact ⟨G2.rules.map (SegRule.shiftIdx G1.size) ++ ext, by simp only [List.append_assoc]⟩
    have hcomb_len : G1.size + G2.size ≤ cur.length := by
      rcases hpre with ⟨ext, rfl⟩; simp [SegSLP.size]
    have hexp2 : ∀ j < G2.rules.length, expandRule cur (G1.size + j) = expandRule G2.rules j := by
      intro j hj
      rcases hpre with ⟨ext, rfl⟩
      rw [expandRule_append_prefix hwf0 ext (G1.size + j) (by simp [comb0, SegSLP.size]; omega)]
      exact expandRule_append_shifted_right G1.wf G2.wf j hj
    have hM2_le : G2.maxReps ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 := by
      rcases hpre with ⟨ext, rfl⟩
      have h1 := foldl_max_ge (G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size) ++ ext) 1
      rw [List.foldl_append, List.foldl_append, foldl_max_map_shiftIdx]
      have hge1 : 1 ≤ G1.rules.foldl (fun acc r => max acc r.repsOf) 1 := foldl_max_ge G1.rules 1
      have hmono : ∀ (l : List SegRule) (a b : Nat), a ≤ b →
          l.foldl (fun acc r => max acc r.repsOf) a ≤ l.foldl (fun acc r => max acc r.repsOf) b := by
        intro l; induction l with
        | nil => intro a b h; exact h
        | cons x xs ihl => intro a b h; exact ihl (max a x.repsOf) (max b x.repsOf) (by omega)
      exact Nat.le_trans (hmono G2.rules 1 _ hge1) (foldl_max_ge ext _)
    have h1 := foldl_max_ge cur 1
    dsimp only [compSymAux]
    rw [task.optHeight_sound G2 htwf]
    cases hh : segsOptHeight (task.expand G2.rules) with
    | none =>
      dsimp only
      have hnil := (segsOptHeight_none_iff _).mp hh
      have hwf' : SegRulesWF (cur ++ [SegRule.empty]) := segRulesWF_append_extra hwfC (fun j hj => by
        have : j = 0 := by simp at hj; omega
        subst this; trivial)
      have hmax' : (cur ++ [SegRule.empty]).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
        foldl_max_append_bound cur [SegRule.empty] (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h1)
      have hg0 : (cur ++ [SegRule.empty])[cur.length]? = some SegRule.empty := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      refine ⟨⟨[SegRule.empty], rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
      rw [expandRule_eq_of_getElem? hwf' hg0, hnil]; exact compSymSem_nil G1 yLo
    | some hCur =>
      dsimp only
      have hqspec := queryConstSlopeGlobal_spec G1 yLo hCur
      dsimp only at hqspec
      cases hq : queryConstSlopeGlobal G1 (buildSpans G1.rules) (buildTags G1.rules) yLo hCur with
      | some s =>
        dsimp only
        have hall : ∀ h2, segsOptHeight (task.expand G2.rules) = some h2 →
            ∀ seg ∈ sliceSegsX G1.expand yLo h2, seg.logSlope = s := by
          intro h2 hh2; rw [hh] at hh2; injection hh2 with hEq; subst hEq
          exact hqspec.1 s hq
        have hsem_fast := compSymSem_const_slope G1 (task.expand G2.rules) yLo s hall
        cases task with
        | rule idx2 da2 db2 =>
          dsimp only [SymTask.wf] at htwf
          let extra : List SegRule := [SegRule.shift (G1.size + idx2) da2 (db2 + s)]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp [extra] at hj; omega
            subst this; simp only [extra, List.getElem_cons_zero, SegRule.wf, SegSLP.size] at hcomb_len ⊢; omega)
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h1)
          have hg0 : (cur ++ extra)[cur.length]? = some (SegRule.shift (G1.size + idx2) da2 (db2 + s)) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfC extra (G1.size + idx2) (by simp only [SegSLP.size] at hcomb_len ⊢; omega),
              hexp2 idx2 htwf]
          have hsh : shiftSegs da2 (db2 + s) (expandRule G2.rules idx2) =
              shiftSegs 0 s (shiftSegs da2 db2 (expandRule G2.rules idx2)) := by
            rw [shiftSegs_comp]; congr 1 <;> omega
          rw [hsh]; exact hsem_fast
        | geomRange dx0 a s0 b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf] at htwf
          let extra : List SegRule :=
            [SegRule.geomRun (dx0.scale (da2 + (jStart : Int) * a)) a (s0 + db2 + (jStart : Int) * b + s) b cnt]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            have : j = 0 := by simp [extra] at hj; omega
            subst this; trivial)
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
              exact Nat.le_trans htwf hM2_le)
          have hg0 : (cur ++ extra)[cur.length]? = extra[0]? := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp; omega⟩
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only [extra]
          have hsh : expandGeomRunAux (dx0.scale (da2 + (jStart : Int) * a)) a (s0 + db2 + (jStart : Int) * b + s) b 0 cnt =
              shiftSegs 0 s (shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart cnt)) := by
            rw [shiftSegs_comp, shiftSegs_expandGeomRunAux]
            have hoff := expandGeomRunAux_offset (dx0.scale (0 + da2)) a (s0 + (s + db2)) b jStart 0 cnt
            rw [Nat.add_zero] at hoff; rw [← hoff, DyadPos.scale_add_exp]
            congr 1
            · congr 1; omega
            · omega
          rw [hsh]; exact hsem_fast
        | repRange c2 da2 db2 cnt =>
          dsimp only [SymTask.wf] at htwf
          let n := cur.length
          let extra : List SegRule := [SegRule.repeat (G1.size + c2) cnt, SegRule.shift n da2 (db2 + s)]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
            · simp only [extra, List.getElem_cons_zero, SegRule.wf, SegSLP.size] at hcomb_len ⊢; omega
            · simp [extra, SegRule.wf, n])
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact Nat.le_trans htwf.2 hM2_le
              · exact h1)
          have hg0 : (cur ++ extra)[n]? = some (SegRule.repeat (G1.size + c2) cnt) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          have hg1 : (cur ++ extra)[n + 1]? = some (SegRule.shift n da2 (db2 + s)) := by
            rw [List.getElem?_append_right (by omega)]; simp [extra, n]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp⟩
          rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfC extra (G1.size + c2) (by simp only [SegSLP.size] at hcomb_len ⊢; omega),
              hexp2 c2 htwf.1]
          have hsh : shiftSegs da2 (db2 + s) (expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 cnt) =
              shiftSegs 0 s (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 cnt)) := by
            rw [shiftSegs_comp]; congr 1 <;> omega
          rw [hsh]; exact hsem_fast
        | affRepRange c2 a b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf] at htwf
          let n := cur.length
          let extra : List SegRule :=
            [SegRule.affineRepeat (G1.size + c2) a b cnt,
             SegRule.shift n (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)]
          have hwf' : SegRulesWF (cur ++ extra) := segRulesWF_append_extra hwfC (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by simp [extra] at hj; omega) with rfl | rfl
            · simp only [extra, List.getElem_cons_zero, SegRule.wf, SegSLP.size] at hcomb_len ⊢; omega
            · simp [extra, SegRule.wf, n])
          have hmax' : (cur ++ extra).foldl (fun acc r => max acc r.repsOf) 1 ≤ cur.foldl (fun acc r => max acc r.repsOf) 1 :=
            foldl_max_append_bound cur extra (fun r hr => by
              simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact Nat.le_trans htwf.2 hM2_le
              · exact h1)
          have hg0 : (cur ++ extra)[n]? = some (SegRule.affineRepeat (G1.size + c2) a b cnt) := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp [extra]
          have hg1 : (cur ++ extra)[n + 1]? = some (SegRule.shift n (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)) := by
            rw [List.getElem?_append_right (by omega)]; simp [extra, n]
          refine ⟨⟨extra, rfl⟩, hwf', hmax', by simp, ?_, by simp⟩
          rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfC extra (G1.size + c2) (by simp only [SegSLP.size] at hcomb_len ⊢; omega),
              hexp2 c2 htwf.1]
          have hsh : shiftSegs (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b + s)
                (expandAffineRepeatAux (expandRule G2.rules c2) a b 0 cnt) =
              shiftSegs 0 s (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) a b jStart cnt)) := by
            have hoff := shiftSegs_expandAffineRepeatAux_offset (expandRule G2.rules c2) a b jStart 0 cnt
            rw [Nat.add_zero] at hoff; rw [← hoff, shiftSegs_comp, shiftSegs_comp]
            congr 1 <;> omega
          rw [hsh]; exact hsem_fast
      | none =>
        dsimp only
        have hK_pos : 1 ≤ countSlopeChanges (sliceSegsX G1.expand yLo hCur) := hqspec.2 hq
        have hTB_eq : taskSlopeBreaks G1 (task.expand G2.rules) yLo = countSlopeChanges (sliceSegsX G1.expand yLo hCur) := by
          unfold taskSlopeBreaks; rw [hh]
        cases task with
        | rule idx2 da2 db2 =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          rw [List.getElem?_eq_getElem htwf]
          have hrwf2 := G2.wf idx2 htwf
          have hexpR := expandRule_eq_of_wf G2.wf htwf
          have hdepR := symTreeDepth_eq_of_wf G2.wf htwf
          have hreps_le : (G2.rules[idx2]'htwf).repsOf ≤ G2.maxReps :=
            foldl_max_mem G2.rules 1 _ (List.getElem_mem htwf)
          cases hr2 : G2.rules[idx2]'htwf with
          | empty =>
            rw [hr2] at hexpR; rw [hexpR] at hh; simp [shiftSegs, segsOptHeight] at hh
          | single seg =>
            dsimp only
            rw [hr2] at hexpR hdepR; rw [hexpR] at hh hTB_eq ⊢
            dsimp only [symTreeDepthStep] at hdepR
            simp only [shiftSegs, List.map_cons, List.map_nil, segsOptHeight, optAddPos, Option.some.injEq] at hh
            rw [hTB_eq, hdepR]; subst hh
            exact compSym_leaf_step G1 cur hwfC hpre1 yLo (seg.dx.scale da2) (seg.logSlope + db2) 0 hK_pos
          | geomRun dx0 a s0 b len =>
            rw [hr2] at hexpR hdepR hreps_le; dsimp only [symTreeDepthStep, SegRule.repsOf] at hexpR hdepR hreps_le
            have hrec := ih cur (.geomRange dx0 a s0 b da2 db2 0 len) yLo hpre hwfC hreps_le (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            rw [hexpR]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_d : ceilLog2 len ≤ symTreeDepth G2.rules idx2 := by omega
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b 0 len)) yLo)
              (show 5 * ceilLog2 len + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | shift c da' db' =>
            rw [hr2] at hrwf2 hexpR hdepR; dsimp only [SegRule.wf, symTreeDepthStep] at hrwf2 hexpR hdepR
            have hrec := ih cur (.rule c (da2 + da') (db2 + db')) yLo hpre hwfC (by dsimp [SymTask.wf]; omega) (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            have hsh_eq : shiftSegs da2 db2 (expandRule G2.rules idx2) = shiftSegs (da2 + da') (db2 + db') (expandRule G2.rules c) := by
              rw [hexpR, shiftSegs_comp]
            rw [hsh_eq]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs (da2 + da') (db2 + db') (expandRule G2.rules c)) yLo)
              (show 5 * symTreeDepth G2.rules c + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | «repeat» c reps =>
            rw [hr2] at hrwf2 hexpR hdepR hreps_le; dsimp only [SegRule.wf, symTreeDepthStep, SegRule.repsOf] at hrwf2 hexpR hdepR hreps_le
            have hrec := ih cur (.repRange c da2 db2 reps) yLo hpre hwfC ⟨by omega, hreps_le⟩ (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            rw [hexpR]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c) 0 0 0 reps)) yLo)
              (show 5 * (ceilLog2 reps + 1 + symTreeDepth G2.rules c) + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | affineRepeat c a b reps =>
            rw [hr2] at hrwf2 hexpR hdepR hreps_le; dsimp only [SegRule.wf, symTreeDepthStep, SegRule.repsOf] at hrwf2 hexpR hdepR hreps_le
            have hrec := ih cur (.affRepRange c a b da2 db2 0 reps) yLo hpre hwfC ⟨by omega, hreps_le⟩ (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            rw [hexpR]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c) a b 0 reps)) yLo)
              (show 5 * (ceilLog2 reps + 1 + symTreeDepth G2.rules c) + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * symTreeDepth G2.rules idx2 + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          | cat l r =>
            rw [hr2] at hrwf2 hexpR hdepR; dsimp only [SegRule.wf, symTreeDepthStep] at hrwf2 hdepR
            have hL := ih cur (.rule l da2 db2) yLo hpre hwfC (by dsimp [SymTask.wf]; omega) (by dsimp [SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur (.rule l da2 db2) yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : (SymTask.rule l da2 db2).optHeight (buildSpans G2.rules) = segsOptHeight (shiftSegs da2 db2 (expandRule G2.rules l)) :=
              SymTask.optHeight_sound G2 (.rule l da2 db2) (by dsimp [SymTask.wf]; omega)
            rw [hyMid]
            have hR := ih cur1 (.rule r da2 db2) (optAddPos yLo (segsOptHeight (shiftSegs da2 db2 (expandRule G2.rules l))))
              hpre_cur1 hwf1 (by dsimp [SymTask.wf]; omega) (by dsimp [SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 (.rule r da2 db2)
                (optAddPos yLo (segsOptHeight (shiftSegs da2 db2 (expandRule G2.rules l)))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandRule G2.rules idx2) =
                shiftSegs da2 db2 (expandRule G2.rules l) ++ shiftSegs da2 db2 (expandRule G2.rules r) := by
              rw [hexpR, shiftSegs_append]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR _ _ yLo
              (symTreeDepth G2.rules idx2) (symTreeDepth G2.rules l) (symTreeDepth G2.rules r)
              (by omega) (by omega) (by omega) ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1
              he2 hwf2 hmax2 hr2' hsemR hlen2
        | geomRange dx0 a s0 b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          have hcnt_ne : cnt ≠ 0 := fun h0 => by subst h0; simp [expandGeomRunAux, shiftSegs, segsOptHeight] at hh
          simp only [hcnt_ne, ↓reduceIte]
          by_cases h1c : cnt = 1
          · subst h1c; simp only [↓reduceIte]
            have hex1 : shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart 1) =
                [⟨dx0.scale (da2 + (jStart : Int) * a), s0 + db2 + (jStart : Int) * b⟩] := by
              simp only [expandGeomRunAux, shiftSegs, List.map_cons, List.map_nil, DyadPos.scale_add_exp]
              congr 1; congr 1
              · congr 1; omega
              · omega
            rw [hex1] at hh hTB_eq ⊢
            simp only [segsOptHeight, optAddPos, Option.some.injEq] at hh
            rw [hTB_eq]; subst hh
            exact compSym_leaf_step G1 cur hwfC hpre1 yLo (dx0.scale (da2 + (jStart : Int) * a))
              (s0 + db2 + (jStart : Int) * b) (ceilLog2 1) hK_pos
          · simp only [h1c, ↓reduceIte]
            have hge2 : 2 ≤ cnt := by omega
            let mid := cnt / 2; let rem := cnt - mid
            let tL := SymTask.geomRange dx0 a s0 b da2 db2 jStart mid
            let tR := SymTask.geomRange dx0 a s0 b da2 db2 (jStart + mid) rem
            have hDL : ceilLog2 mid < ceilLog2 cnt := Nat.lt_of_succ_le (ceilLog2_div2_succ_le hge2)
            have hDR : ceilLog2 rem < ceilLog2 cnt := Nat.lt_of_succ_le (ceilLog2_sub_div2_succ_le hge2)
            have hL := ih cur tL yLo hpre hwfC (by dsimp [tL, SymTask.wf, mid]; omega) (by dsimp [tL, SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur tL yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : tL.optHeight (buildSpans G2.rules) = segsOptHeight (tL.expand G2.rules) :=
              SymTask.optHeight_sound G2 tL (by dsimp [tL, SymTask.wf, mid]; omega)
            rw [hyMid]
            have hR := ih cur1 tR (optAddPos yLo (segsOptHeight (tL.expand G2.rules)))
              hpre_cur1 hwf1 (by dsimp [tR, SymTask.wf, rem]; omega) (by dsimp [tR, SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 tR
                (optAddPos yLo (segsOptHeight (tL.expand G2.rules))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandGeomRunAux dx0 a s0 b jStart cnt) =
                tL.expand G2.rules ++ tR.expand G2.rules := by
              dsimp only [tL, tR, SymTask.expand]
              rw [← shiftSegs_append, expandGeomRunAux_eq_affineRepeat, expandGeomRunAux_eq_affineRepeat, expandGeomRunAux_eq_affineRepeat]
              rw [show cnt = mid + rem by omega, expandAffineRepeatAux_split]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR (tL.expand G2.rules) (tR.expand G2.rules) yLo
              (ceilLog2 cnt) (ceilLog2 mid) (ceilLog2 rem) hDL hDR (by omega)
              ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1 he2 hwf2 hmax2 hr2' hsemR hlen2
        | repRange c2 da2 db2 cnt =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          have hcnt_ne : cnt ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, shiftSegs, segsOptHeight] at hh
          simp only [hcnt_ne, ↓reduceIte]
          by_cases h1c : cnt = 1
          · subst h1c; simp only [↓reduceIte]
            have hrec := ih cur (.rule c2 da2 db2) yLo hpre hwfC htwf.1 (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            have hex1 : expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 1 = expandRule G2.rules c2 := by
              simp [expandAffineRepeatAux, shiftSegs_zero]
            rw [hex1]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs da2 db2 (expandRule G2.rules c2)) yLo)
              (show 5 * symTreeDepth G2.rules c2 + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * (ceilLog2 1 + 1 + symTreeDepth G2.rules c2) + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          · simp only [h1c, ↓reduceIte]
            have hge2 : 2 ≤ cnt := by omega
            let mid := cnt / 2; let rem := cnt - mid
            let tL := SymTask.repRange c2 da2 db2 mid
            let tR := SymTask.repRange c2 da2 db2 rem
            have hDL : ceilLog2 mid + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [mid]; have := ceilLog2_div2_succ_le hge2; omega
            have hDR : ceilLog2 rem + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [rem, mid]; have := ceilLog2_sub_div2_succ_le hge2; omega
            have hL := ih cur tL yLo hpre hwfC ⟨htwf.1, by dsimp [mid]; omega⟩ (by dsimp [tL, SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur tL yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : tL.optHeight (buildSpans G2.rules) = segsOptHeight (tL.expand G2.rules) :=
              SymTask.optHeight_sound G2 tL ⟨htwf.1, by dsimp [mid]; omega⟩
            rw [hyMid]
            have hR := ih cur1 tR (optAddPos yLo (segsOptHeight (tL.expand G2.rules)))
              hpre_cur1 hwf1 ⟨htwf.1, by dsimp [rem]; omega⟩ (by dsimp [tR, SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 tR
                (optAddPos yLo (segsOptHeight (tL.expand G2.rules))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 cnt) =
                tL.expand G2.rules ++ tR.expand G2.rules := by
              dsimp only [tL, tR, SymTask.expand]
              rw [← shiftSegs_append, show cnt = mid + rem by omega, expandAffineRepeatAux_split]
              have h0 : expandAffineRepeatAux (expandRule G2.rules c2) 0 0 (0 + mid) rem =
                  expandAffineRepeatAux (expandRule G2.rules c2) 0 0 0 rem := by
                have hoff := shiftSegs_expandAffineRepeatAux_offset (expandRule G2.rules c2) 0 0 mid 0 rem
                rw [Nat.add_zero, Int.mul_zero, shiftSegs_zero] at hoff
                rw [Nat.zero_add, ← hoff]
              rw [h0]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR (tL.expand G2.rules) (tR.expand G2.rules) yLo
              (ceilLog2 cnt + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 mid + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 rem + 1 + symTreeDepth G2.rules c2) hDL hDR (by omega)
              ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1 he2 hwf2 hmax2 hr2' hsemR hlen2
        | affRepRange c2 a b da2 db2 jStart cnt =>
          dsimp only [SymTask.wf, SymTask.depth, SymTask.expand] at htwf hf hh hTB_eq ⊢
          have hcnt_ne : cnt ≠ 0 := fun h0 => by subst h0; simp [expandAffineRepeatAux, shiftSegs, segsOptHeight] at hh
          simp only [hcnt_ne, ↓reduceIte]
          by_cases h1c : cnt = 1
          · subst h1c; simp only [↓reduceIte]
            have hrec := ih cur (.rule c2 (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b)) yLo hpre hwfC htwf.1 (by dsimp [SymTask.depth]; omega)
            dsimp only [SymTask.expand, SymTask.depth] at hrec
            have hex1 : shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) a b jStart 1) =
                shiftSegs (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b) (expandRule G2.rules c2) := by
              simp only [expandAffineRepeatAux, List.append_nil, shiftSegs_comp]
            rw [hex1]; refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
            have hle_m := Nat.mul_le_mul_left (taskSlopeBreaks G1 (shiftSegs (da2 + (jStart : Int) * a) (db2 + (jStart : Int) * b) (expandRule G2.rules c2)) yLo)
              (show 5 * symTreeDepth G2.rules c2 + (14 * (G1.dagDepth + 1) + 1) ≤ 5 * (ceilLog2 1 + 1 + symTreeDepth G2.rules c2) + (14 * (G1.dagDepth + 1) + 1) by omega)
            exact Nat.le_trans hrec.2.2.2.2.2 (by omega)
          · simp only [h1c, ↓reduceIte]
            have hge2 : 2 ≤ cnt := by omega
            let mid := cnt / 2; let rem := cnt - mid
            let tL := SymTask.affRepRange c2 a b da2 db2 jStart mid
            let tR := SymTask.affRepRange c2 a b da2 db2 (jStart + mid) rem
            have hDL : ceilLog2 mid + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [mid]; have := ceilLog2_div2_succ_le hge2; omega
            have hDR : ceilLog2 rem + 1 + symTreeDepth G2.rules c2 < ceilLog2 cnt + 1 + symTreeDepth G2.rules c2 := by
              dsimp only [rem, mid]; have := ceilLog2_sub_div2_succ_le hge2; omega
            have hL := ih cur tL yLo hpre hwfC ⟨htwf.1, by dsimp [mid]; omega⟩ (by dsimp [tL, SymTask.depth]; omega)
            dsimp only at hL ⊢
            generalize hpL : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur tL yLo = pL at hL ⊢
            rcases pL with ⟨cur1, outL⟩; dsimp only at hL ⊢
            obtain ⟨⟨e1, he1⟩, hwf1, hmax1, hl1, hsemL, hlen1⟩ := hL
            have hpre_cur1 : ∃ ext, cur1 = comb0 ++ ext := by rcases hpre with ⟨e0, rfl⟩; exact ⟨e0 ++ e1, by rw [he1, List.append_assoc]⟩
            have hyMid : tL.optHeight (buildSpans G2.rules) = segsOptHeight (tL.expand G2.rules) :=
              SymTask.optHeight_sound G2 tL ⟨htwf.1, by dsimp [mid]; omega⟩
            rw [hyMid]
            have hR := ih cur1 tR (optAddPos yLo (segsOptHeight (tL.expand G2.rules)))
              hpre_cur1 hwf1 ⟨htwf.1, by dsimp [rem]; omega⟩ (by dsimp [tR, SymTask.depth]; omega)
            dsimp only at hR ⊢
            generalize hpR : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules) fuel cur1 tR
                (optAddPos yLo (segsOptHeight (tL.expand G2.rules))) = pR at hR ⊢
            rcases pR with ⟨cur2, outR⟩; dsimp only at hR ⊢
            obtain ⟨he2, hwf2, hmax2, hr2', hsemR, hlen2⟩ := hR
            have happ_eq : shiftSegs da2 db2 (expandAffineRepeatAux (expandRule G2.rules c2) a b jStart cnt) =
                tL.expand G2.rules ++ tR.expand G2.rules := by
              dsimp only [tL, tR, SymTask.expand]
              rw [← shiftSegs_append, show cnt = mid + rem by omega, expandAffineRepeatAux_split]
            rw [happ_eq] at hTB_eq ⊢
            exact compSym_cat_step G1 cur cur1 cur2 outL outR (tL.expand G2.rules) (tR.expand G2.rules) yLo
              (ceilLog2 cnt + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 mid + 1 + symTreeDepth G2.rules c2)
              (ceilLog2 rem + 1 + symTreeDepth G2.rules c2) hDL hDR (by omega)
              ⟨e1, he1⟩ hwf1 hmax1 hl1 hsemL hlen1 he2 hwf2 hmax2 hr2' hsemR hlen2

/-- Compressed overlap break count `K_comp(G1, G2)` on the active image `[0, H(G2)]` of `G2`. -/
def symOverlapBreaks (G1 G2 : SegSLP) : Nat :=
  match segsOptHeight G2.expand with
  | none => 0
  | some h2 => countSlopeChanges (sliceSegsX G1.expand none h2)

/-- Full symmetric `SegSLP ∘ SegSLP` composition (ZERO unrolling of `G1` or `G2`!). -/
def compSegSLP_sym_raw (G1 G2 : SegSLP) : List SegRule × Nat :=
  let spans1 := buildSpans G1.rules
  let spans2 := buildSpans G2.rules
  let tags1 := buildTags G1.rules
  match spans2[G2.root]? with
  | some (_, some h2) =>
    let cur0 := G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)
    let pBody := compSymAux G1 G2 spans1 spans2 tags1 (G2.symDepth + 1) cur0 (.rule G2.root 0 0) none
    match spans1[G1.root]? with
    | some (some w1, _) =>
      match h2.cmp w1 with
      | .lt =>
        let pTail := splitRuleByXAux G1.rules spans1 G1.size pBody.1 G1.root h2
        (pTail.1 ++ [SegRule.cat pBody.2 pTail.2.2], pTail.1.length)
      | _ => pBody
    | _ => pBody
  | _ => (G1.rules, G1.root)

theorem compSegSLP_sym_raw_spec (G1 G2 : SegSLP) :
    let res := compSegSLP_sym_raw G1 G2
    SegRulesWF res.1 ∧
    res.2 < res.1.length ∧
    res.1.foldl (fun acc r => max acc r.repsOf) 1 ≤ max G1.maxReps G2.maxReps ∧
    res.1.length ≤ G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
      symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
    (∀ x : DyadPos, evalPtAux (expandRule res.1 res.2) x none =
      evalPtAux G1.expand (evalPtAux G2.expand x none) none) := by
  have hsp1 := buildSpans_sound G1.rules G1.wf
  have hsp2 := buildSpans_sound G2.rules G2.wf
  dsimp only [compSegSLP_sym_raw]
  rw [hsp2.2 G2.root G2.hroot]
  cases hh2 : segsOptHeight (expandRule G2.rules G2.root) with
  | none =>
    dsimp only
    have hnil2 := (segsOptHeight_none_iff _).mp hh2
    refine ⟨G1.wf, G1.hroot, Nat.le_max_left _ _, by dsimp [SegSLP.size]; omega, ?_⟩
    intro x; simp only [SegSLP.expand, hnil2, evalPtAux]
  | some h2 =>
    dsimp only
    have hne2 : G2.expand ≠ [] := fun h => by simp only [SegSLP.expand] at h; rw [h] at hh2; cases hh2
    obtain ⟨w2, hw2⟩ := segsOptWidth_some_of_ne_nil hne2
    let cur0 := G1.rules ++ G2.rules.map (SegRule.shiftIdx G1.size)
    have hwf0 : SegRulesWF cur0 := segRulesWF_append_shifted G1.wf G2.wf
    have hmax0 : cur0.foldl (fun acc r => max acc r.repsOf) 1 ≤ max G1.maxReps G2.maxReps := by
      simp only [cur0, List.foldl_append, foldl_max_map_shiftIdx]
      have hgen : ∀ (l : List SegRule) (init : Nat),
          l.foldl (fun acc r => max acc r.repsOf) init ≤ max init (l.foldl (fun acc r => max acc r.repsOf) 1) := by
        intro l; induction l with
        | nil => intro init; simp; omega
        | cons x xs ih =>
          intro init; simp only [List.foldl_cons]
          have h1 := ih (max init x.repsOf)
          have h2 : xs.foldl (fun acc r => max acc r.repsOf) 1 ≤ xs.foldl (fun acc r => max acc r.repsOf) (max 1 x.repsOf) := by
            have hm : ∀ (ls : List SegRule) (a b : Nat), a ≤ b →
                ls.foldl (fun acc r => max acc r.repsOf) a ≤ ls.foldl (fun acc r => max acc r.repsOf) b := by
              intro ls; induction ls with
              | nil => intro _ _ h; exact h
              | cons y ys ihl => intro a b h; exact ihl (max a y.repsOf) (max b y.repsOf) (by omega)
            exact hm xs 1 (max 1 x.repsOf) (by omega)
          have hx : x.repsOf ≤ xs.foldl (fun acc r => max acc r.repsOf) (max 1 x.repsOf) :=
            Nat.le_trans (by omega) (foldl_max_ge xs (max 1 x.repsOf))
          omega
      exact hgen G2.rules (G1.rules.foldl (fun acc r => max acc r.repsOf) 1)
    have hbody := compSymAux_spec G1 G2 (G2.symDepth + 1) cur0 (.rule G2.root 0 0) none
      ⟨[], by simp [cur0]⟩ hwf0 G2.hroot (by dsimp [SymTask.depth, SegSLP.symDepth]; omega)
    dsimp only at hbody ⊢
    generalize hpB : compSymAux G1 G2 (buildSpans G1.rules) (buildSpans G2.rules) (buildTags G1.rules)
        (G2.symDepth + 1) cur0 (.rule G2.root 0 0) none = pBody at hbody ⊢
    rcases pBody with ⟨curB, bodyIdx⟩; dsimp only at hbody ⊢
    obtain ⟨⟨eB, heB⟩, hwfB, hmaxB, hbody_lt, hsemB, hlenB⟩ := hbody
    simp only [SymTask.expand, shiftSegs_zero, SymTask.depth] at hsemB hlenB
    have hTB_eq : taskSlopeBreaks G1 G2.expand none = symOverlapBreaks G1 G2 := by
      unfold taskSlopeBreaks symOverlapBreaks SegSLP.expand; rfl
    change CompSymSem G1 G2.expand none (expandRule curB bodyIdx) at hsemB
    rw [show expandRule G2.rules G2.root = G2.expand from rfl] at hlenB
    rw [hTB_eq] at hlenB
    have hlen_cur0 : cur0.length = G1.size + G2.size := by simp [cur0, SegSLP.size]
    obtain ⟨hhBody, hevBody⟩ := hsemB.2 w2 h2 hw2 hh2
    have hwBody : segsOptWidth (expandRule curB bodyIdx) = some w2 := by rw [hsemB.1, hw2]
    have hev_le : ∀ x : DyadPos, x.cmp w2 ≠ .gt →
        evalPtAux (expandRule curB bodyIdx) x none = evalPtAux G1.expand (evalPtAux G2.expand x none) none := by
      intro x hx
      rw [hevBody x hx]
      exact evalPtAux_sliceSegsX G1.expand none h2 (evalPtAux G2.expand x none) (evalPtAux_le_height G2.expand w2 h2 x hw2 hh2 hx)
    have hcase_no_tail : (∀ h1, segsOptWidth G1.expand = some h1 → h2.cmp h1 ≠ .lt) →
        SegRulesWF curB ∧ bodyIdx < curB.length ∧
        curB.foldl (fun acc r => max acc r.repsOf) 1 ≤ max G1.maxReps G2.maxReps ∧
        curB.length ≤ G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
          symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
        (∀ x : DyadPos, evalPtAux (expandRule curB bodyIdx) x none =
          evalPtAux G1.expand (evalPtAux G2.expand x none) none) := by
      intro hge
      refine ⟨hwfB, hbody_lt, Nat.le_trans hmaxB hmax0, ?_, ?_⟩
      · rw [show symTreeDepth G2.rules G2.root = G2.symDepth from rfl, ← Nat.add_assoc] at hlenB
        omega
      · intro x
        cases hxw : x.cmp w2 with
        | lt | eq => exact hev_le x (by rw [hxw]; intro c; cases c)
        | gt =>
          obtain ⟨hB, hhB⟩ := segsOptHeight_some_of_ne_nil (sliceSegsX_ne_nil G1.expand none h2)
          rw [evalPtAux_of_gt_width hwBody (by rw [hhBody]; exact hhB) hxw,
              evalPtAux_of_gt_width hw2 hh2 hxw]
          cases hw1 : segsOptWidth G1.expand with
          | none =>
            have hnil1 := (segsOptWidth_none_iff _).mp hw1
            rw [hnil1] at hhB ⊢
            simp only [sliceSegsX, cutPrefixByX, segsOptWidth, segsOptHeight, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hhB
            subst hhB; rfl
          | some w1 =>
            have hne1 : G1.expand ≠ [] := fun h => by rw [h] at hw1; cases hw1
            obtain ⟨h1, hh1⟩ := segsOptHeight_some_of_ne_nil hne1
            have hge1 := hge w1 hw1
            cases hc21 : h2.cmp w1 with
            | lt => exact absurd hc21 hge1
            | eq =>
              have heq21 := (DyadPos.cmp_eq_iff h2 w1).mp hc21
              subst heq21
              rw [sliceSegsX_full hw1, hh1] at hhB; injection hhB with hEq; subst hEq
              rw [evalPtAux_of_gt_width hw1 hh1 (DyadPos.cmp_gt_add_left h2 (x.sub w2)), DyadPos.add_sub_left]
            | gt =>
              have hS : sliceSegsX G1.expand none h2 = G1.expand ++ [⟨h2.sub w1, 0⟩] := by
                simp only [sliceSegsX, cutPrefixByX, hw1, hc21]
              rw [hS, segsOptHeight_append, hh1] at hhB
              simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hhB
              subst hhB
              have hgt_sum : (h2.add (x.sub w2)).cmp w1 = .gt :=
                DyadPos.cmp_flip_lt_gt (DyadPos.cmp_lt_trans (DyadPos.cmp_flip_gt_lt hc21) (DyadPos.cmp_lt_add_right h2 (x.sub w2)))
              rw [evalPtAux_of_gt_width hw1 hh1 hgt_sum, DyadPos.add_sub_right hc21, DyadPos.add_assoc]
    rw [hsp1.2 G1.root G1.hroot]
    cases hw1 : segsOptWidth (expandRule G1.rules G1.root) with
    | none =>
      dsimp only
      exact hcase_no_tail (fun w1 hw1' => by change segsOptWidth (expandRule G1.rules G1.root) = some w1 at hw1'; rw [hw1] at hw1'; cases hw1')
    | some w1 =>
      dsimp only
      cases hc21 : h2.cmp w1 with
      | eq | gt =>
        dsimp only
        exact hcase_no_tail (fun w1' hw1' => by
          change segsOptWidth (expandRule G1.rules G1.root) = some w1' at hw1'
          rw [hw1] at hw1'; injection hw1' with hEq; subst hEq; rw [hc21]; intro c; cases c)
      | lt =>
        dsimp only
        have hpre1B : ∃ ext, curB = G1.rules ++ ext :=
          ⟨G2.rules.map (SegRule.shiftIdx G1.size) ++ eB, by rw [heB]; simp only [cur0, List.append_assoc]⟩
        have hspl := splitRuleByXAux_spec G1.rules G1.wf G1.size curB G1.root h2 w1
          hpre1B hwfB G1.hroot G1.hroot hw1 hc21
        dsimp only at hspl ⊢
        generalize hpT : splitRuleByXAux G1.rules (buildSpans G1.rules) G1.size curB G1.root h2 = pTail at hspl ⊢
        rcases pTail with ⟨curT, _, tailIdx⟩; dsimp only at hspl ⊢
        obtain ⟨⟨eT, heT⟩, hwfT, hmaxT, _, htail_lt, _, hexpT, hlenT⟩ := hspl
        have hbody_ltT : bodyIdx < curT.length := by rw [heT]; simp; omega
        have hwf' : SegRulesWF (curT ++ [SegRule.cat bodyIdx tailIdx]) := segRulesWF_append_extra hwfT (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [SegRule.wf]; omega)
        have hmax' : (curT ++ [SegRule.cat bodyIdx tailIdx]).foldl (fun acc r => max acc r.repsOf) 1 ≤
            curT.foldl (fun acc r => max acc r.repsOf) 1 :=
          foldl_max_append_bound curT [SegRule.cat bodyIdx tailIdx] (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact foldl_max_ge curT 1)
        have hg0 : (curT ++ [SegRule.cat bodyIdx tailIdx])[curT.length]? = some (SegRule.cat bodyIdx tailIdx) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨hwf', by simp, Nat.le_trans hmax' (Nat.le_trans hmaxT (Nat.le_trans hmaxB hmax0)), ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]
          rw [show ruleDepth G1.rules G1.root = G1.dagDepth from rfl] at hlenT
          rw [show symTreeDepth G2.rules G2.root = G2.symDepth from rfl, ← Nat.add_assoc] at hlenB
          omega
        · intro x
          rw [expandRule_eq_of_getElem? hwf' hg0]; dsimp only
          rw [expandRule_append_prefix hwfT _ bodyIdx hbody_ltT,
              heT, expandRule_append_prefix hwfB eT bodyIdx hbody_lt,
              ← heT, expandRule_append_prefix hwfT _ tailIdx htail_lt, hexpT]
          have happ := evalPtAux_append_split (expandRule curB bodyIdx) (splitSegsByX (expandRule G1.rules G1.root) h2).2 x none
          rw [hwBody] at happ; dsimp only at happ
          cases hxw : x.cmp w2 with
          | lt | eq =>
            rw [hxw] at happ; rw [happ]
            exact hev_le x (by rw [hxw]; intro c; cases c)
          | gt =>
            have hS_eq : sliceSegsX G1.expand none h2 = (splitSegsByX G1.expand h2).1 :=
              cutPrefixByX_of_le hw1 (by rw [hc21]; intro c; cases c)
            obtain ⟨hB, hhB⟩ := segsOptHeight_some_of_ne_nil (sliceSegsX_ne_nil G1.expand none h2)
            rw [hxw, hhBody, hhB] at happ; simp only [optAddPos] at happ
            rw [happ, evalPtAux_yAcc_eq _ (x.sub w2) (some hB), evalPtAux_of_gt_width hw2 hh2 hxw]
            have happ1 := evalPtAux_append_split (splitSegsByX G1.expand h2).1 (splitSegsByX G1.expand h2).2 (h2.add (x.sub w2)) none
            rw [evalPtAux_splitSegsByX] at happ1
            have hw1l := (segsOptWidth_splitSegsByX G1.expand h2 w1 hw1).1 (by rw [hc21]; intro c; cases c)
            rw [hw1l] at happ1; dsimp only at happ1
            rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, ← hS_eq, hhB] at happ1
            simp only [optAddPos] at happ1
            rw [happ1, evalPtAux_yAcc_eq _ (x.sub w2) (some hB)]; rfl

def compSegSLP_sym (G1 G2 : SegSLP) : SegSLP :=
  let res := compSegSLP_sym_raw G1 G2
  have h := compSegSLP_sym_raw_spec G1 G2
  ⟨res.1, h.1, res.2, h.2.1⟩

/-- Headline Theorem 1A: Full Symmetric `SegSLP ∘ SegSLP` Composition Soundness (ZERO unrolling!). -/
theorem theorem_compSegSLP_sym_sound (G1 G2 : SegSLP) :
    (compSegSLP_sym G1 G2).toPA = G2.toPA.comp G1.toPA ∧
    ∀ x : DyadPos, evalSegSLP (compSegSLP_sym G1 G2) x = G1.toPA.evalPt (G2.toPA.evalPt x) := by
  have hspec := compSegSLP_sym_raw_spec G1 G2
  have heval : ∀ x : DyadPos, (compSegSLP_sym G1 G2).toPA.evalPt x = G1.toPA.evalPt (G2.toPA.evalPt x) := by
    intro x
    simp only [SegSLP.toPA, PAHomeo.evalPt, theorem_evalPtAux_simplifySegs]
    exact hspec.2.2.2.2 x
  have hpa : (compSegSLP_sym G1 G2).toPA = G2.toPA.comp G1.toPA := by
    apply theorem_pa_ext_of_evalPt
    intro x; rw [theorem_comp_evalPt]; exact heval x
  refine ⟨hpa, fun x => ?_⟩
  rw [theorem_evalSegSLP_sound, heval]

/-- Headline Theorem 1B: Compressed Size & `maxReps` Preservation for Symmetric `compSegSLP_sym`! -/
theorem theorem_compSegSLP_sym_size_and_reps (G1 G2 : SegSLP) :
    (compSegSLP_sym G1 G2).size ≤ G1.size + G2.size + 7 * (G1.dagDepth + 1) + 3 +
      symOverlapBreaks G1 G2 * (5 * G2.symDepth + 14 * (G1.dagDepth + 1) + 1) ∧
    (compSegSLP_sym G1 G2).maxReps ≤ max G1.maxReps G2.maxReps ∧
    G2.symDepth ≤ (G2.dagDepth + 1) * (log2Nat (G2.maxReps + 1) + 3) := by
  have hspec := compSegSLP_sym_raw_spec G1 G2
  exact ⟨hspec.2.2.2.1, hspec.2.2.1, symTreeDepth_le_dagDepth_mul_log G2⟩

/-! ============================================================================
    PART 2: `OrbitBox` Invariant-Subinterval Family & Automatic `O(1)` `.affineRepeat`
            Self-Squaring (`trySelfSquareOrbitBox`, `compSegSLP_sym_auto`, `compSegSLP_self_square_O1`)
    ============================================================================ -/

private theorem int_succ_mul (m : Nat) (s : Int) : ((m + 1 : Nat) : Int) * s = (m : Int) * s + s := by
  rw [Int.natCast_add, Int.add_mul]; simp

private theorem int_neg_add_self (x : Int) : -x + x = 0 := by omega

theorem DyadPos.add_self_eq_scale_one (d : DyadPos) : d.add d = d.scale 1 := by
  apply DyadPos.eq_of_eqv
  refine DyadInt.eqv_trans (DyadPos.add_eqv d d) ?_
  rw [DyadInt.eqv_iff_common]; intro e he1 he2
  simp only [DyadInt.add, DyadInt.ofDyadPos, DyadPos.scale, DyadPos.mant, Int.le_refl, ↓reduceIte,
             Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one] at he1 he2 ⊢
  have hsp : (d.exp + 1 - e).toNat = (d.exp - e).toNat + 1 := by omega
  rw [hsp, Nat.pow_succ, Int.natCast_mul, Int.add_mul, ← Int.mul_assoc]
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  rw [h2]; omega

theorem DyadPos.scale_lt_of_lt_exp (d : DyadPos) {e1 e2 : Int} (h : e1 < e2) :
    (d.scale e1).cmp (d.scale e2) = .lt := by
  have hsc := DyadPos.cmp_scale d (d.scale (e2 - e1)) e1
  rw [DyadPos.scale_add_exp, show e2 - e1 + e1 = e2 by omega] at hsc
  rw [hsc]
  have hpow : ∀ m : Nat, d.cmp (d.scale ((m + 1 : Nat) : Int)) = .lt := by
    intro m; induction m with
    | zero =>
      change d.cmp (d.scale 1) = .lt
      rw [← DyadPos.add_self_eq_scale_one]
      exact DyadPos.cmp_lt_add_right d d
    | succ k ih =>
      have hstep : d.scale ((k + 1 + 1 : Nat) : Int) = (d.scale ((k + 1 : Nat) : Int)).scale 1 := by
        rw [DyadPos.scale_add_exp]; congr 1
      rw [hstep, ← DyadPos.add_self_eq_scale_one]
      exact DyadPos.cmp_lt_trans ih (DyadPos.cmp_lt_add_right _ _)
  have hge : ∃ m : Nat, e2 - e1 = ((m + 1 : Nat) : Int) := ⟨(e2 - e1).toNat - 1, by omega⟩
  rcases hge with ⟨m, hm⟩
  rw [hm]; exact hpow m

/-- Invariant-subinterval `OrbitBox` specification:
    `G_B = [⟨lo, 0⟩, ⟨x0, +s⟩] ++ B ++ [⟨2 * H(B), -1⟩]` with `s ≥ 1` and `W(B) + x0 = 2^s * x0`. -/
structure OrbitBox where
  core  : SegSLP
  lo    : DyadPos
  x0    : DyadPos
  s     : Int
  hs    : 1 ≤ s
  wb    : DyadPos
  hb    : DyadPos
  hwb   : segsOptWidth core.expand = some wb
  hhb   : segsOptHeight core.expand = some hb
  hbox  : wb.add x0 = x0.scale s

def orbitBoxP2 (B : List Seg) (s : Int) (m : Nat) : List Seg :=
  shiftSegs (-((m : Int) * s)) ((m : Int) * s) (expandAffineRepeatAux B s (-(s + 1)) 0 (m + 1))

theorem orbitBoxP2_succ (B : List Seg) (s : Int) (m : Nat) :
    orbitBoxP2 B s (m + 1) =
    shiftSegs (-(((m + 1 : Nat) : Int) * s)) (((m + 1 : Nat) : Int) * s) B ++
    shiftSegs 0 (-1) (orbitBoxP2 B s m) := by
  unfold orbitBoxP2
  rw [show m + 1 + 1 = 1 + (m + 1) by omega, expandAffineRepeatAux_split, shiftSegs_append]
  congr 1
  · simp [expandAffineRepeatAux, shiftSegs_zero]
  · have hoff := shiftSegs_expandAffineRepeatAux_offset B s (-(s + 1)) 1 0 (m + 1)
    rw [Nat.add_zero] at hoff; rw [← hoff, shiftSegs_comp, shiftSegs_comp]
    congr 1
    · rw [int_succ_mul m s]; omega
    · rw [int_succ_mul m s]; omega

theorem orbitBoxP2_width (B : List Seg) (wb x0 : DyadPos) (s : Int)
    (hwb : segsOptWidth B = some wb) (hbox : wb.add x0 = x0.scale s) :
    ∀ m : Nat, ∃ wP2 : DyadPos,
      segsOptWidth (orbitBoxP2 B s m) = some wP2 ∧
      (x0.scale (-((m : Int) * s))).add wP2 = x0.scale s := by
  intro m; induction m with
  | zero =>
    refine ⟨wb, ?_, ?_⟩
    · simp only [orbitBoxP2, Int.natCast_zero, Int.zero_mul, Int.neg_zero, shiftSegs_zero,
                 expandAffineRepeatAux, List.append_nil, hwb]
    · simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, DyadPos.scale_zero]
      rw [DyadPos.add_comm]; exact hbox
  | succ k ih =>
    rcases ih with ⟨wPrev, hwPrev, hsumPrev⟩
    refine ⟨(wb.scale (-(((k + 1 : Nat) : Int) * s))).add wPrev, ?_, ?_⟩
    · rw [orbitBoxP2_succ, segsOptWidth_append, segsOptWidth_shiftSegs, hwb,
          segsOptWidth_shiftSegs, hwPrev]
      simp [optScalePos, optAddPos, DyadPos.scale_zero]
    · rw [← DyadPos.add_assoc, ← DyadPos.scale_add, DyadPos.add_comm x0 wb, hbox,
          DyadPos.scale_add_exp, int_succ_mul k s, show s + -((k : Int) * s + s) = -((k : Int) * s) by omega]
      exact hsumPrev

theorem orbitBoxP2_height (B : List Seg) (hb : DyadPos) (s : Int)
    (hhb : segsOptHeight B = some hb) :
    ∀ m : Nat, ∃ hP2 : DyadPos,
      segsOptHeight (orbitBoxP2 B s m) = some hP2 ∧
      hP2.add (hb.scale (-(m : Int))) = hb.scale 1 := by
  intro m; induction m with
  | zero =>
    refine ⟨hb, ?_, ?_⟩
    · simp only [orbitBoxP2, Int.natCast_zero, Int.zero_mul, Int.neg_zero, shiftSegs_zero,
                 expandAffineRepeatAux, List.append_nil, hhb]
    · simp only [Int.natCast_zero, Int.neg_zero, DyadPos.scale_zero]
      exact DyadPos.add_self_eq_scale_one hb
  | succ k ih =>
    rcases ih with ⟨hPrev, hhPrev, hsumPrev⟩
    refine ⟨hb.add (hPrev.scale (-1)), ?_, ?_⟩
    · rw [orbitBoxP2_succ, segsOptHeight_append, segsOptHeight_shiftSegs, hhb,
          segsOptHeight_shiftSegs, hhPrev]
      simp only [optScalePos, optAddPos, int_neg_add_self, Int.zero_add, DyadPos.scale_zero]
    · rw [DyadPos.add_assoc,
          show hb.scale (-(((k + 1 : Nat) : Int))) = (hb.scale (-(k : Int))).scale (-1) by
            rw [DyadPos.scale_add_exp]; congr 1; omega,
          ← DyadPos.scale_add, hsumPrev, DyadPos.scale_add_exp,
          show (1 : Int) + -1 = 0 by omega, DyadPos.scale_zero]
      exact DyadPos.add_self_eq_scale_one hb

/-- Constant-size (`box.core.size + 8` rules!) `SegSLP` encoding `G_B^n` for ANY `n ≥ 1`. -/
def orbitBoxRules (box : OrbitBox) (n : Nat) : List SegRule :=
  let k := box.core.size
  let m : Nat := n - 1
  box.core.rules ++
    [ .single ⟨box.lo, 0⟩,
      .single ⟨box.x0.scale (-((m : Int) * box.s)), (n : Int) * box.s⟩,
      .affineRepeat box.core.root box.s (-(box.s + 1)) n,
      .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
      .single ⟨box.hb.scale 1, -(n : Int)⟩,
      .cat k (k + 1),
      .cat (k + 5) (k + 3),
      .cat (k + 6) (k + 4) ]

theorem orbitBoxRules_wf (box : OrbitBox) (n : Nat) : SegRulesWF (orbitBoxRules box n) := by
  unfold orbitBoxRules
  have hroot := box.core.hroot
  exact segRulesWF_append_extra box.core.wf (fun j hj => by
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
    | 2, _ => exact Nat.lt_trans hroot (by simp)
    | 3, _ => simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]; omega
    | 4, _ => trivial
    | 5, _ =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]
      exact ⟨by omega, by omega⟩
    | 6, _ =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]
      exact ⟨by omega, by omega⟩
    | 7, _ =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, SegSLP.size]
      exact ⟨by omega, by omega⟩
    | _ + 8, hj => simp at hj; omega)

def orbitBoxSegSLP (box : OrbitBox) (n : Nat) : SegSLP :=
  ⟨orbitBoxRules box n, orbitBoxRules_wf box n, box.core.size + 7,
   by simp [orbitBoxRules, SegSLP.size]⟩

theorem orbitBoxSegSLP_size (box : OrbitBox) (n : Nat) :
    (orbitBoxSegSLP box n).size = box.core.size + 8 := by
  simp [orbitBoxSegSLP, SegSLP.size, orbitBoxRules]

theorem orbitBoxSegSLP_maxReps (box : OrbitBox) (n : Nat) :
    (orbitBoxSegSLP box n).maxReps ≤ max box.core.maxReps n := by
  unfold SegSLP.maxReps orbitBoxSegSLP orbitBoxRules
  have h1 : 1 ≤ max box.core.maxReps n := Nat.le_trans (foldl_max_ge box.core.rules 1) (Nat.le_max_left _ _)
  rw [List.foldl_append]
  have hgen : ∀ (extra : List SegRule) (init : Nat),
      init ≤ max box.core.maxReps n → (∀ r ∈ extra, r.repsOf ≤ max box.core.maxReps n) →
      extra.foldl (fun acc r => max acc r.repsOf) init ≤ max box.core.maxReps n := by
    intro extra; induction extra with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hall
      simp only [List.foldl_cons]
      have hx := hall x (List.Mem.head _)
      exact ih (max init x.repsOf) (by omega) (fun r hr => hall r (List.Mem.tail _ hr))
  refine hgen _ _ (Nat.le_max_left _ _) (fun r hr => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [SegRule.repsOf]; omega)

theorem orbitBoxSegSLP_expand (box : OrbitBox) (m : Nat) :
    (orbitBoxSegSLP box (m + 1)).expand =
    ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++
      orbitBoxP2 box.core.expand box.s m) ++
    [⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩] := by
  unfold SegSLP.expand orbitBoxSegSLP
  have hwf := orbitBoxRules_wf box (m + 1)
  let k := box.core.size
  let extra : List SegRule :=
    [ .single ⟨box.lo, 0⟩,
      .single ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩,
      .affineRepeat box.core.root box.s (-(box.s + 1)) (m + 1),
      .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
      .single ⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩,
      .cat k (k + 1),
      .cat (k + 5) (k + 3),
      .cat (k + 6) (k + 4) ]
  have hrules : orbitBoxRules box (m + 1) = box.core.rules ++ extra := by
    simp [orbitBoxRules, extra, k]
  dsimp only; rw [hrules] at hwf ⊢
  have hg : ∀ j < 8, (box.core.rules ++ extra)[k + j]? = extra[j]? := fun j _ => by
    rw [List.getElem?_append_right (by simp [k, SegSLP.size]), show k + j - box.core.rules.length = j by simp [k, SegSLP.size]]
  have h0 : (box.core.rules ++ extra)[k]? = some (.single ⟨box.lo, 0⟩) := by
    have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
  have h1 : (box.core.rules ++ extra)[k + 1]? = some (.single ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩) := hg 1 (by omega)
  have h2 : (box.core.rules ++ extra)[k + 2]? = some (.affineRepeat box.core.root box.s (-(box.s + 1)) (m + 1)) := hg 2 (by omega)
  have h3 : (box.core.rules ++ extra)[k + 3]? = some (.shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s)) := hg 3 (by omega)
  have h4 : (box.core.rules ++ extra)[k + 4]? = some (.single ⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩) := hg 4 (by omega)
  have h5 : (box.core.rules ++ extra)[k + 5]? = some (.cat k (k + 1)) := hg 5 (by omega)
  have h6 : (box.core.rules ++ extra)[k + 6]? = some (.cat (k + 5) (k + 3)) := hg 6 (by omega)
  have h7 : (box.core.rules ++ extra)[k + 7]? = some (.cat (k + 6) (k + 4)) := hg 7 (by omega)
  rw [expandRule_eq_of_getElem? hwf h7]; dsimp only
  rw [expandRule_eq_of_getElem? hwf h6, expandRule_eq_of_getElem? hwf h4]; dsimp only
  rw [expandRule_eq_of_getElem? hwf h5, expandRule_eq_of_getElem? hwf h3]; dsimp only
  rw [expandRule_eq_of_getElem? hwf h0, expandRule_eq_of_getElem? hwf h1, expandRule_eq_of_getElem? hwf h2]; dsimp only
  rw [expandRule_append_prefix box.core.wf extra box.core.root box.core.hroot]
  rfl

theorem orbitBoxSegSLP_width_height (box : OrbitBox) (m : Nat) :
    segsOptWidth (orbitBoxSegSLP box (m + 1)).expand = some ((box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)) ∧
    segsOptHeight (orbitBoxSegSLP box (m + 1)).expand = some ((box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)) := by
  rw [orbitBoxSegSLP_expand]
  obtain ⟨wP2, hwP2, hsumW⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox m
  obtain ⟨hP2, hhP2, hsumH⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb m
  constructor
  · rw [segsOptWidth_append, segsOptWidth_append, hwP2]
    simp only [segsOptWidth, optAddPos, DyadPos.add_assoc, hsumW]
  · rw [segsOptHeight_append, segsOptHeight_append, hhP2]
    simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_succ_mul m box.s,
               show -((m : Int) * box.s) + ((m : Int) * box.s + box.s) = box.s by omega,
               show (1 : Int) + -((m + 1 : Nat) : Int) = -(m : Int) by omega,
               DyadPos.add_assoc, hsumH]

/-- Exact piecewise evaluation of `G_B^{m+1}` across its 4 canonical blocks (reused for `G_B ∘ G_B^n = G_B^{n+1}`). -/
private theorem orbitBox_eval_decomp (box : OrbitBox) (m : Nat) (x : DyadPos) :
    let P2 := orbitBoxP2 box.core.expand box.s m
    let W := (box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)
    let w1 := box.x0.scale (-((m : Int) * box.s))
    (x.cmp box.lo ≠ .gt → evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = x) ∧
    (∀ u : DyadPos, x = box.lo.add u → u.cmp w1 ≠ .gt →
      evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = box.lo.add (u.scale (((m + 1 : Nat) : Int) * box.s))) ∧
    (∀ wP2 u : DyadPos, segsOptWidth P2 = some wP2 → x = (box.lo.add w1).add u → u.cmp wP2 ≠ .gt →
      evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = (box.lo.add (box.x0.scale box.s)).add (evalPtAux P2 u none)) ∧
    (∀ hP2 u : DyadPos, segsOptHeight P2 = some hP2 → x = (box.lo.add (box.x0.scale box.s)).add u → u.cmp (box.hb.scale 1) ≠ .gt →
      evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none =
        ((box.lo.add (box.x0.scale box.s)).add hP2).add (u.scale (-((m + 1 : Nat) : Int)))) ∧
    (x.cmp W = .gt → evalPtAux (orbitBoxSegSLP box (m + 1)).expand x none = x) := by
  dsimp only
  obtain ⟨wP20, hwP20, hsumW⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox m
  obtain ⟨hP20, hhP20, hsumH⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb m
  have hW_exp : segsOptWidth ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++
      orbitBoxP2 box.core.expand box.s m) = some (box.lo.add (box.x0.scale box.s)) := by
    rw [segsOptWidth_append, hwP20]; simp only [segsOptWidth, optAddPos, DyadPos.add_assoc, hsumW]
  have hH_exp : segsOptHeight ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++
      orbitBoxP2 box.core.expand box.s m) = some ((box.lo.add (box.x0.scale box.s)).add hP20) := by
    rw [segsOptHeight_append, hhP20]
    simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_succ_mul m box.s, show -((m : Int) * box.s) + ((m : Int) * box.s + box.s) = box.s by omega]
  have hprefix_w : segsOptWidth ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] : List Seg) =
      some (box.lo.add (box.x0.scale (-((m : Int) * box.s)))) := by simp [segsOptWidth, optAddPos]
  have hprefix_h : segsOptHeight ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] : List Seg) =
      some (box.lo.add (box.x0.scale box.s)) := by
    simp only [segsOptHeight, optAddPos, DyadPos.scale_zero, DyadPos.scale_add_exp,
               int_succ_mul m box.s, show -((m : Int) * box.s) + ((m : Int) * box.s + box.s) = box.s by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hle
    rw [orbitBoxSegSLP_expand, List.append_assoc, List.cons_append, evalPtAux_head_le _ _ x hle, DyadPos.scale_zero]
  · intro u hx hu; subst hx
    rw [orbitBoxSegSLP_expand, List.append_assoc, List.cons_append, evalPtAux_head_gt, DyadPos.scale_zero]
    rw [List.cons_append, evalPtAux_head_le _ _ u hu]
  · intro wP2 u hwP2 hx hu; subst hx
    rw [hwP20] at hwP2; injection hwP2 with hEq; subst hEq
    have hle_tot : ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u).cmp (box.lo.add (box.x0.scale box.s)) ≠ .gt := by
      rw [DyadPos.add_assoc, DyadPos.cmp_add_left, ← hsumW, DyadPos.cmp_add_left]; exact hu
    rw [orbitBoxSegSLP_expand]
    have happ1 := evalPtAux_append_split
      ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++ orbitBoxP2 box.core.expand box.s m)
      [⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩]
      ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u) none
    rw [hW_exp] at happ1; dsimp only at happ1
    cases hc : ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u).cmp (box.lo.add (box.x0.scale box.s)) with
    | gt => exact absurd hc hle_tot
    | lt | eq =>
      rw [hc] at happ1; rw [happ1]
      have happ2 := evalPtAux_append_split [⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩]
        (orbitBoxP2 box.core.expand box.s m) ((box.lo.add (box.x0.scale (-((m : Int) * box.s)))).add u) none
      rw [hprefix_w] at happ2; dsimp only at happ2
      rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hprefix_h] at happ2
      simp only [optAddPos] at happ2
      rw [happ2, evalPtAux_yAcc_eq _ u (some (box.lo.add (box.x0.scale box.s)))]; rfl
  · intro hP2 u hhP2 hx hu; subst hx
    rw [hhP20] at hhP2; injection hhP2 with hEq; subst hEq
    rw [orbitBoxSegSLP_expand]
    have happ := evalPtAux_append_split
      ([⟨box.lo, 0⟩, ⟨box.x0.scale (-((m : Int) * box.s)), ((m + 1 : Nat) : Int) * box.s⟩] ++ orbitBoxP2 box.core.expand box.s m)
      [⟨box.hb.scale 1, -((m + 1 : Nat) : Int)⟩]
      ((box.lo.add (box.x0.scale box.s)).add u) none
    rw [hW_exp] at happ; dsimp only at happ
    rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, hH_exp] at happ
    simp only [optAddPos] at happ
    rw [happ, evalPtAux_yAcc_eq _ u (some ((box.lo.add (box.x0.scale box.s)).add hP20)),
        evalPtAux_head_le _ _ u hu]; rfl
  · intro hgt
    obtain ⟨hW, hH⟩ := orbitBoxSegSLP_width_height box m
    rw [evalPtAux_of_gt_width hW hH hgt, DyadPos.add_comm]
    exact DyadPos.sub_add_cancel hgt

/-- Exact step composition law: `G_B ∘ G_B^{m+1} = G_B^{m+2}` (ZERO unrolling of `B`!). -/
theorem orbitBoxSegSLP_comp_succ (box : OrbitBox) (m : Nat) :
    (orbitBoxSegSLP box (m + 1)).toPA.comp (orbitBoxSegSLP box 1).toPA =
    (orbitBoxSegSLP box (m + 2)).toPA := by
  apply theorem_pa_ext_of_evalPt
  intro x
  rw [theorem_comp_evalPt]
  simp only [SegSLP.toPA, PAHomeo.evalPt, theorem_evalPtAux_simplifySegs]
  obtain ⟨wP2m, hwP2m, hsumWm⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox m
  obtain ⟨hP2m, hhP2m, hsumHm⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb m
  obtain ⟨wP2s, hwP2s, hsumWs⟩ := orbitBoxP2_width box.core.expand box.wb box.x0 box.s box.hwb box.hbox (m + 1)
  obtain ⟨hP2s, hhP2s, hsumHs⟩ := orbitBoxP2_height box.core.expand box.hb box.s box.hhb (m + 1)
  have hB1_w : segsOptWidth (orbitBoxP2 box.core.expand box.s 0) = some box.wb := by
    simp [orbitBoxP2, expandAffineRepeatAux, shiftSegs_zero, box.hwb]
  have hB1_h : segsOptHeight (orbitBoxP2 box.core.expand box.s 0) = some box.hb := by
    simp [orbitBoxP2, expandAffineRepeatAux, shiftSegs_zero, box.hhb]
  have hB1_eq : orbitBoxP2 box.core.expand box.s 0 = box.core.expand := by
    simp [orbitBoxP2, expandAffineRepeatAux, shiftSegs_zero]
  have hdec1 := orbitBox_eval_decomp box 0
  have hdecM := orbitBox_eval_decomp box m
  have hdecS := orbitBox_eval_decomp box (m + 1)
  -- Case split on x across the 4 exact domain intervals of G_B^{m+2}:
  cases hlo : x.cmp box.lo with
  | lt | eq =>
    have hle : x.cmp box.lo ≠ .gt := by rw [hlo]; intro c; cases c
    rw [(hdecM x).1 hle, (hdec1 x).1 hle, (hdecS x).1 hle]
  | gt =>
    let u0 := x.sub box.lo
    have hx0 : x = box.lo.add u0 := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hlo).symm
    let w1s := box.x0.scale (-(((m + 1 : Nat) : Int) * box.s))
    let w1m := box.x0.scale (-((m : Int) * box.s))
    have hw1_step : w1s.add (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) = w1m := by
      dsimp only [w1s, w1m]
      rw [← DyadPos.scale_add, DyadPos.add_comm box.x0 box.wb, box.hbox, DyadPos.scale_add_exp, int_succ_mul m box.s]
      congr 1; omega
    cases hu1 : u0.cmp w1s with
    | lt | eq =>
      have hle_s : u0.cmp w1s ≠ .gt := by rw [hu1]; intro c; cases c
      have hlt_m : u0.cmp w1m = .lt := by
        rw [← hw1_step]; exact DyadPos.cmp_le_lt_trans hle_s (DyadPos.cmp_lt_add_right w1s _)
      rw [(hdecM x).2.1 u0 hx0 (by rw [hlt_m]; intro c; cases c)]
      rw [(hdecS x).2.1 u0 hx0 hle_s]
      have hle_x0 : (u0.scale (((m + 1 : Nat) : Int) * box.s)).cmp (box.x0.scale (-(((0 : Nat) : Int) * box.s))) ≠ .gt := by
        simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, DyadPos.scale_zero]
        have hsc := DyadPos.cmp_scale u0 w1s (((m + 1 : Nat) : Int) * box.s)
        dsimp only [w1s] at hsc
        rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero] at hsc
        rw [hsc]; exact hle_s
      rw [(hdec1 _).2.1 _ rfl hle_x0]
      rw [DyadPos.scale_add_exp, show ((0 + 1 : Nat) : Int) = 1 from rfl, Int.one_mul, int_succ_mul (m + 1) box.s]
    | gt =>
      cases hu2 : u0.cmp w1m with
      | lt | eq =>
        -- Copy 0 of P2(m+1): `x = lo + w1s + v` with `v ≤ wb * 2^{-(m+1)s}`
        have hle_m : u0.cmp w1m ≠ .gt := by rw [hu2]; intro c; cases c
        let v := u0.sub w1s
        have hu0_v : u0 = w1s.add v := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hu1).symm
        have hv_le_c0 : v.cmp (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) ≠ .gt := by
          rw [← DyadPos.cmp_add_left w1s, ← hu0_v, hw1_step]; exact hle_m
        have hv_le_p2s : v.cmp wP2s ≠ .gt := by
          have hw_split : wP2s = (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add wP2m := by
            have hw2 := hwP2s
            rw [orbitBoxP2_succ, segsOptWidth_append, segsOptWidth_shiftSegs, box.hwb,
                segsOptWidth_shiftSegs, hwP2m] at hw2
            simp only [optScalePos, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hw2
            exact hw2.symm
          rw [hw_split]; exact DyadPos.cmp_le_trans hv_le_c0 (by rw [DyadPos.cmp_lt_add_right]; intro c; cases c)
        have hxv : x = (box.lo.add w1s).add v := by rw [hx0, hu0_v, DyadPos.add_assoc]
        rw [(hdecM x).2.1 u0 hx0 hle_m, (hdecS x).2.2.1 wP2s v hwP2s hxv hv_le_p2s]
        have hu_sc : u0.scale (((m + 1 : Nat) : Int) * box.s) = box.x0.add (v.scale (((m + 1 : Nat) : Int) * box.s)) := by
          rw [hu0_v, DyadPos.scale_add]; dsimp only [w1s]
          rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero]
        have hv_sc_le : (v.scale (((m + 1 : Nat) : Int) * box.s)).cmp box.wb ≠ .gt := by
          have hsc := DyadPos.cmp_scale v (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) (((m + 1 : Nat) : Int) * box.s)
          rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero] at hsc
          rw [hsc]; exact hv_le_c0
        have hy_eq : box.lo.add (u0.scale (((m + 1 : Nat) : Int) * box.s)) =
            (box.lo.add (box.x0.scale (-(((0 : Nat) : Int) * box.s)))).add (v.scale (((m + 1 : Nat) : Int) * box.s)) := by
          simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, DyadPos.scale_zero, hu_sc, DyadPos.add_assoc]
        rw [(hdec1 _).2.2.1 box.wb _ hB1_w hy_eq hv_sc_le, hB1_eq]
        congr 1
        have happ := evalPtAux_append_split
          (shiftSegs (-(((m + 1 : Nat) : Int) * box.s)) (((m + 1 : Nat) : Int) * box.s) box.core.expand)
          (shiftSegs 0 (-1) (orbitBoxP2 box.core.expand box.s m)) v none
        rw [← orbitBoxP2_succ, segsOptWidth_shiftSegs, box.hwb] at happ; dsimp only [optScalePos] at happ
        cases hvc : v.cmp (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))) with
        | gt => exact absurd hvc hv_le_c0
        | lt | eq =>
          rw [hvc] at happ; rw [happ]
          rw [evalPtAux_shiftSegs _ _ box.core.expand box.wb v box.hwb hv_le_c0]
          simp only [Int.neg_neg, int_neg_add_self, DyadPos.scale_zero]
      | gt =>
        cases hu3 : u0.cmp (box.x0.scale box.s) with
        | lt | eq =>
          -- Copies 1..m+1 of P2(m+1) = shiftSegs 0 (-1) (P2(m)):
          have hle_xs : u0.cmp (box.x0.scale box.s) ≠ .gt := by rw [hu3]; intro c; cases c
          let v := u0.sub w1m
          have hu0_v : u0 = w1m.add v := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hu2).symm
          have hv_le_p2m : v.cmp wP2m ≠ .gt := by
            rw [← DyadPos.cmp_add_left w1m, ← hu0_v, hsumWm]; exact hle_xs
          have hxv_m : x = (box.lo.add w1m).add v := by rw [hx0, hu0_v, DyadPos.add_assoc]
          have hxv_s : x = (box.lo.add w1s).add ((box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add v) := by
            rw [hx0, hu0_v, ← hw1_step, DyadPos.add_assoc, DyadPos.add_assoc]
          have hw_split : wP2s = (box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add wP2m := by
            have hw2 := hwP2s
            rw [orbitBoxP2_succ, segsOptWidth_append, segsOptWidth_shiftSegs, box.hwb,
                segsOptWidth_shiftSegs, hwP2m] at hw2
            simp only [optScalePos, optAddPos, DyadPos.scale_zero, Option.some.injEq] at hw2
            exact hw2.symm
          have hv_le_p2s : ((box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add v).cmp wP2s ≠ .gt := by
            rw [hw_split, DyadPos.cmp_add_left]; exact hv_le_p2m
          rw [(hdecM x).2.2.1 wP2m v hwP2m hxv_m hv_le_p2m]
          rw [(hdecS x).2.2.1 wP2s _ hwP2s hxv_s hv_le_p2s]
          have hev_le_h1 : (evalPtAux (orbitBoxP2 box.core.expand box.s m) v none).cmp (box.hb.scale 1) ≠ .gt := by
            have h1 := evalPtAux_le_height _ wP2m hP2m v hwP2m hhP2m hv_le_p2m
            have hlt2 : hP2m.cmp (box.hb.scale 1) = .lt := by rw [← hsumHm]; exact DyadPos.cmp_lt_add_right hP2m _
            have hlt3 := DyadPos.cmp_le_lt_trans h1 hlt2
            rw [hlt3]; intro c; cases c
          rw [(hdec1 _).2.2.2.1 box.hb _ hB1_h rfl hev_le_h1]
          have happ := evalPtAux_append_split
            (shiftSegs (-(((m + 1 : Nat) : Int) * box.s)) (((m + 1 : Nat) : Int) * box.s) box.core.expand)
            (shiftSegs 0 (-1) (orbitBoxP2 box.core.expand box.s m))
            ((box.wb.scale (-(((m + 1 : Nat) : Int) * box.s))).add v) none
          rw [← orbitBoxP2_succ, segsOptWidth_shiftSegs, box.hwb] at happ; dsimp only [optScalePos] at happ
          rw [DyadPos.cmp_gt_add_left, DyadPos.add_sub_left, segsOptHeight_shiftSegs, box.hhb] at happ
          simp only [optScalePos, int_neg_add_self, DyadPos.scale_zero, optAddPos] at happ
          rw [happ, evalPtAux_yAcc_eq _ v (some box.hb)]
          rw [evalPtAux_shiftSegs 0 (-1) _ wP2m v hwP2m (by rw [DyadPos.scale_zero]; exact hv_le_p2m)]
          simp only [optAddRight, Int.neg_zero, Int.zero_add, DyadPos.scale_zero, DyadPos.add_assoc,
                     show -((0 + 1 : Nat) : Int) = -1 from rfl]
        | gt =>
          -- Right contraction block `[lo + x0*2^s, lo + x0*2^s + 2*hb]` or trailing ray `> W`:
          let v := u0.sub (box.x0.scale box.s)
          have hu0_v : u0 = (box.x0.scale box.s).add v := by rw [DyadPos.add_comm]; exact (DyadPos.sub_add_cancel hu3).symm
          have hxv : x = (box.lo.add (box.x0.scale box.s)).add v := by rw [hx0, hu0_v, DyadPos.add_assoc]
          cases hv2 : v.cmp (box.hb.scale 1) with
          | lt | eq =>
            have hle_2hb : v.cmp (box.hb.scale 1) ≠ .gt := by rw [hv2]; intro c; cases c
            rw [(hdecM x).2.2.2.1 hP2m v hhP2m hxv hle_2hb]
            rw [(hdecS x).2.2.2.1 hP2s v hhP2s hxv hle_2hb]
            have hsum_le : (hP2m.add (v.scale (-((m + 1 : Nat) : Int)))).cmp (box.hb.scale 1) ≠ .gt := by
              rw [← hsumHm, DyadPos.cmp_add_left]
              have hsc := DyadPos.cmp_scale v (box.hb.scale 1) (-((m + 1 : Nat) : Int))
              rw [DyadPos.scale_add_exp, show (1 : Int) + -((m + 1 : Nat) : Int) = -(m : Int) by omega] at hsc
              rw [hsc]; exact hle_2hb
            have hy_eq : ((box.lo.add (box.x0.scale box.s)).add hP2m).add (v.scale (-((m + 1 : Nat) : Int))) =
                (box.lo.add (box.x0.scale box.s)).add (hP2m.add (v.scale (-((m + 1 : Nat) : Int)))) :=
              DyadPos.add_assoc _ _ _
            rw [(hdec1 _).2.2.2.1 box.hb _ hB1_h hy_eq hsum_le]
            have hh_split : hP2s = box.hb.add (hP2m.scale (-1)) := by
              have hh2 := hhP2s
              rw [orbitBoxP2_succ, segsOptHeight_append, segsOptHeight_shiftSegs, box.hhb,
                  segsOptHeight_shiftSegs, hhP2m] at hh2
              simp only [optScalePos, optAddPos, int_neg_add_self, Int.zero_add, DyadPos.scale_zero, Option.some.injEq] at hh2
              exact hh2.symm
            rw [hh_split, show -((0 + 1 : Nat) : Int) = -1 from rfl, DyadPos.scale_add, DyadPos.scale_add_exp]
            simp only [show -((m + 1 : Nat) : Int) + -1 = -((m + 2 : Nat) : Int) by omega, DyadPos.add_assoc]
          | gt =>
            have hgt_W : x.cmp ((box.lo.add (box.x0.scale box.s)).add (box.hb.scale 1)) = .gt := by
              rw [hxv, DyadPos.cmp_add_left]; exact hv2
            rw [(hdecM x).2.2.2.2 hgt_W, (hdec1 x).2.2.2.2 hgt_W, (hdecS x).2.2.2.2 hgt_W]

/-- Additive power-closure law for `OrbitBox`: `G_B^{n1} ∘ G_B^{n2} = G_B^{n1 + n2}`! -/
theorem theorem_orbitBox_comp_add (box : OrbitBox) :
    ∀ n1 n2 : Nat, 1 ≤ n1 → 1 ≤ n2 →
      (orbitBoxSegSLP box n1).toPA.comp (orbitBoxSegSLP box n2).toPA =
      (orbitBoxSegSLP box (n1 + n2)).toPA := by
  intro n1 n2 h1 h2
  induction n2 with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rcases (show ∃ m, n1 = m + 1 from ⟨n1 - 1, by omega⟩) with ⟨m, rfl⟩
      exact orbitBoxSegSLP_comp_succ box m
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hstep : (orbitBoxSegSLP box (k' + 2)).toPA =
          (orbitBoxSegSLP box (k' + 1)).toPA.comp (orbitBoxSegSLP box 1).toPA :=
        (orbitBoxSegSLP_comp_succ box k').symm
      rw [hstep, ← theorem_pa_comp_assoc, ih hk1]
      rcases (show ∃ m, n1 + (k' + 1) = m + 1 from ⟨n1 + k', by omega⟩) with ⟨m, hm⟩
      rw [hm, show n1 + (k' + 2) = m + 2 by omega]
      exact orbitBoxSegSLP_comp_succ box m

/-- Automatic `O(1)` `.affineRepeat` OrbitBox self-squaring detector (exact Lean mirror of Python `try_detect_orbit_box_self_square`). -/
def trySelfSquareOrbitBox (G : SegSLP) : Option SegSLP :=
  match G.rules[G.root]? with
  | some (.cat idx6 idx4) =>
    match G.rules[idx6]?, G.rules[idx4]? with
    | some (.cat idx5 idx3), some (.single sR) =>
      match G.rules[idx5]?, G.rules[idx3]? with
      | some (.cat idx0 idx1), some (.shift idx2 daSh dbSh) =>
        match G.rules[idx0]?, G.rules[idx1]?, G.rules[idx2]? with
        | some (.single sLo), some (.single sExp), some (.affineRepeat c a b n) =>
          if hcond :
              sLo.logSlope = 0 ∧ 1 ≤ a ∧ 1 ≤ n ∧ b = -(a + 1) ∧
              daSh = -(((n - 1 : Nat) : Int) * a) ∧ dbSh = ((n - 1 : Nat) : Int) * a ∧
              sExp.logSlope = (n : Int) * a ∧ sR.logSlope = -(n : Int) ∧ c < G.rules.length then
            let spans := buildSpans G.rules
            match hsp : spans[c]? with
            | some (some wb, some hb) =>
              let x0 := sExp.dx.scale (((n - 1 : Nat) : Int) * a)
              if hbox : wb.add x0 = x0.scale a ∧ sR.dx = hb.scale 1 then
                let prefRules := G.rules.take (c + 1)
                have hpref_len : prefRules.length = c + 1 := List.length_take_of_le (by omega)
                have hpref_wf : SegRulesWF prefRules := fun i hi => by
                  have hi' : i < G.rules.length := by omega
                  rw [List.getElem_take]; exact G.wf i hi'
                let coreG : SegSLP := ⟨prefRules, hpref_wf, c, by omega⟩
                have hpref_eq : G.rules = prefRules ++ G.rules.drop (c + 1) := (List.take_append_drop (c + 1) G.rules).symm
                have hcore_exp : coreG.expand = expandRule G.rules c := by
                  unfold SegSLP.expand; dsimp only [coreG]
                  have hex := expandRule_append_prefix hpref_wf (G.rules.drop (c + 1)) c (by omega)
                  rw [← hpref_eq] at hex; exact hex.symm
                have hsp_c := (buildSpans_sound G.rules G.wf).2 c hcond.2.2.2.2.2.2.2.2
                have hwb_c : segsOptWidth coreG.expand = some wb := by
                  rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1; exact congrArg Prod.fst h1
                have hhb_c : segsOptHeight coreG.expand = some hb := by
                  rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1; exact congrArg Prod.snd h1
                let box : OrbitBox := ⟨coreG, sLo.dx, x0, a, hcond.2.1, wb, hb, hwb_c, hhb_c, hbox.1⟩
                some (orbitBoxSegSLP box (2 * n))
              else none
            | _ => none
          else none
        | _, _, _ => none
      | _, _ => none
    | _, _ => none
  | _ => none

theorem trySelfSquareOrbitBox_sound (G G2 : SegSLP) (h : trySelfSquareOrbitBox G = some G2) :
    G2.toPA = G.toPA.comp G.toPA ∧
    G2.size ≤ G.size + 4 ∧
    G2.maxReps ≤ 2 * G.maxReps := by
  unfold trySelfSquareOrbitBox at h
  have hrg := G.hroot
  cases hroot : G.rules[G.root]? with
  | none => rw [hroot] at h; cases h
  | some rRoot =>
    rw [hroot] at h
    cases rRoot with
    | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => cases h
    | cat idx6 idx4 =>
      dsimp only at h
      have hwfRoot := G.wf G.root G.hroot
      rw [List.getElem?_eq_getElem G.hroot] at hroot; injection hroot with hRootEq
      rw [hRootEq] at hwfRoot; simp only [SegRule.wf] at hwfRoot
      cases h6 : G.rules[idx6]? with
      | none => rw [h6] at h; cases h
      | some r6 =>
        rw [h6] at h
        cases r6 with
        | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => cases h
        | cat idx5 idx3 =>
          cases h4 : G.rules[idx4]? with
          | none => rw [h4] at h; cases h
          | some r4 =>
            rw [h4] at h
            cases r4 with
            | empty | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
            | single sR =>
              dsimp only at h
              have hwf6 := G.wf idx6 (by omega)
              rw [List.getElem?_eq_getElem (by omega : idx6 < G.rules.length)] at h6; injection h6 with h6Eq
              rw [h6Eq] at hwf6; simp only [SegRule.wf] at hwf6
              cases h5 : G.rules[idx5]? with
              | none => rw [h5] at h; cases h
              | some r5 =>
                rw [h5] at h
                cases r5 with
                | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ => cases h
                | cat idx0 idx1 =>
                  cases h3 : G.rules[idx3]? with
                  | none => rw [h3] at h; cases h
                  | some r3 =>
                    rw [h3] at h
                    cases r3 with
                    | empty | single _ | geomRun _ _ _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
                    | shift idx2 daSh dbSh =>
                      dsimp only at h
                      have hwf3 := G.wf idx3 (by omega)
                      rw [List.getElem?_eq_getElem (by omega : idx3 < G.rules.length)] at h3; injection h3 with h3Eq
                      rw [h3Eq] at hwf3; simp only [SegRule.wf] at hwf3
                      cases h0 : G.rules[idx0]? with
                      | none => rw [h0] at h; cases h
                      | some r0 =>
                        rw [h0] at h
                        cases r0 with
                        | empty | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
                        | single sLo =>
                          cases h1 : G.rules[idx1]? with
                          | none => rw [h1] at h; cases h
                          | some r1 =>
                            rw [h1] at h
                            cases r1 with
                            | empty | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | affineRepeat _ _ _ _ | cat _ _ => cases h
                            | single sExp =>
                              cases h2 : G.rules[idx2]? with
                              | none => rw [h2] at h; cases h
                              | some r2 =>
                                rw [h2] at h
                                cases r2 with
                                | empty | single _ | geomRun _ _ _ _ _ | shift _ _ _ | «repeat» _ _ | cat _ _ => cases h
                                | affineRepeat c a b n =>
                                  dsimp only at h
                                  have hwf2 := G.wf idx2 (by omega)
                                  have hi2 : idx2 < G.rules.length := by omega
                                  rw [List.getElem?_eq_getElem hi2] at h2; injection h2 with h2Eq
                                  rw [h2Eq] at hwf2; simp only [SegRule.wf] at hwf2
                                  split at h
                                  · rename_i hcond
                                    split at h
                                    · rename_i wb hb hsp
                                      split at h
                                      · rename_i hbox
                                        injection h with hG2; subst hG2
                                        -- Reconstruct exact `box` and show `G.expand = (orbitBoxSegSLP box n).expand`!
                                        obtain ⟨hlo0, ha1, hn1, hb_eq, hda_eq, hdb_eq, hsexp, hsr, hc_lt⟩ := hcond
                                        obtain ⟨hbox_w, hrdx⟩ := hbox
                                        have hcore_max : (G.rules.take (c + 1)).foldl (fun acc r => max acc r.repsOf) 1 ≤ G.maxReps := by
                                          unfold SegSLP.maxReps
                                          conv => rhs; rw [← List.take_append_drop (c + 1) G.rules, List.foldl_append]
                                          exact foldl_max_ge (G.rules.drop (c + 1)) _
                                        have hn_le_M : n ≤ G.maxReps := by
                                          have hm := foldl_max_mem G.rules 1 _ (List.getElem_mem hi2)
                                          rw [h2Eq] at hm; exact hm
                                        have hsz : (G.rules.take (c + 1)).length + 8 ≤ G.size + 4 := by
                                          rw [List.length_take_of_le (by omega)]; unfold SegSLP.size
                                          have := G.hroot; omega
                                        have hpref_len : (G.rules.take (c + 1)).length = c + 1 := List.length_take_of_le (by omega)
                                        have hpref_wf : SegRulesWF (G.rules.take (c + 1)) := fun i hi => by
                                          have : i < G.rules.length := by omega
                                          rw [List.getElem_take]; exact G.wf i this
                                        let coreG : SegSLP := ⟨G.rules.take (c + 1), hpref_wf, c, by omega⟩
                                        have hcore_exp : coreG.expand = expandRule G.rules c := by
                                          unfold SegSLP.expand; dsimp only [coreG]
                                          have hex := expandRule_append_prefix hpref_wf (G.rules.drop (c + 1)) c (by omega)
                                          rw [List.take_append_drop] at hex; exact hex.symm
                                        have hsp_c := (buildSpans_sound G.rules G.wf).2 c hc_lt
                                        have hwb_c : segsOptWidth coreG.expand = some wb := by
                                          rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1'; exact congrArg Prod.fst h1'
                                        have hhb_c : segsOptHeight coreG.expand = some hb := by
                                          rw [hcore_exp]; rw [hsp_c] at hsp; injection hsp with h1'; exact congrArg Prod.snd h1'
                                        let box' : OrbitBox := ⟨coreG, sLo.dx, sExp.dx.scale (((n - 1 : Nat) : Int) * a),
                                          a, ha1, wb, hb, hwb_c, hhb_c, hbox_w⟩
                                        have hG_exp : G.expand = (orbitBoxSegSLP box' n).expand := by
                                          have hm_eq : n = (n - 1) + 1 := by omega
                                          conv => rhs; rw [hm_eq, orbitBoxSegSLP_expand]
                                          unfold SegSLP.expand
                                          have hr7 : G.rules[G.root]? = some (.cat idx6 idx4) := by rw [List.getElem?_eq_getElem G.hroot, hRootEq]
                                          have hr6 : G.rules[idx6]? = some (.cat idx5 idx3) := by rw [List.getElem?_eq_getElem (by omega), h6Eq]
                                          have hr3 : G.rules[idx3]? = some (.shift idx2 daSh dbSh) := by rw [List.getElem?_eq_getElem (by omega), h3Eq]
                                          have hr2 : G.rules[idx2]? = some (.affineRepeat c a b n) := by rw [List.getElem?_eq_getElem hi2, h2Eq]
                                          rw [expandRule_eq_of_getElem? G.wf hr7]; dsimp only
                                          rw [expandRule_eq_of_getElem? G.wf hr6, expandRule_eq_of_getElem? G.wf h4]; dsimp only
                                          rw [expandRule_eq_of_getElem? G.wf h5, expandRule_eq_of_getElem? G.wf hr3]; dsimp only
                                          rw [expandRule_eq_of_getElem? G.wf h0, expandRule_eq_of_getElem? G.wf h1,
                                              expandRule_eq_of_getElem? G.wf hr2]; dsimp only
                                          change ([sLo] ++ [sExp] ++ shiftSegs daSh dbSh (expandAffineRepeatAux (expandRule G.rules c) a b 0 n)) ++ [sR] = _
                                          dsimp only [box']
                                          have hcore_exp' : expandRule coreG.rules coreG.root = expandRule G.rules c := hcore_exp
                                          rcases sLo with ⟨loDx, loSl⟩
                                          rcases sExp with ⟨expDx, expSl⟩
                                          rcases sR with ⟨rDx, rSl⟩
                                          dsimp only at hlo0 hsexp hsr hrdx ⊢
                                          rw [hcore_exp', hlo0, hb_eq, hda_eq, hdb_eq, hsexp, hsr, hrdx]
                                          have hsExp_dx : (expDx.scale (((n - 1 : Nat) : Int) * a)).scale (-(((n - 1 : Nat) : Int) * a)) = expDx := by
                                            rw [DyadPos.scale_add_exp, show (((n - 1 : Nat) : Int) * a) + -(((n - 1 : Nat) : Int) * a) = 0 by omega, DyadPos.scale_zero]
                                          simp only [orbitBoxP2, hsExp_dx, List.cons_append, List.nil_append]
                                          rw [show ((n - 1 + 1 : Nat) : Int) = (n : Int) by omega]
                                          rw [show n - 1 + 1 = n by omega]
                                        have hG_pa : G.toPA = (orbitBoxSegSLP box' n).toPA := by
                                          unfold SegSLP.toPA; simp only [hG_exp]
                                        refine ⟨?_, ?_, ?_⟩
                                        · rw [hG_pa, theorem_orbitBox_comp_add box' n n hn1 hn1, show n + n = 2 * n by omega]
                                        · rw [orbitBoxSegSLP_size]; exact hsz
                                        · refine Nat.le_trans (orbitBoxSegSLP_maxReps _ (2 * n)) ?_
                                          dsimp only [SegSLP.maxReps]
                                          unfold SegSLP.maxReps at hcore_max hn_le_M
                                          omega
                                      · cases h
                                    · cases h
                                  · cases h

/-- Full symmetric `SegSLP ∘ SegSLP` with automatic `O(1)` `.affineRepeat` periodic-orbit self-squaring! -/
def compSegSLP_sym_auto (G1 G2 : SegSLP) : SegSLP :=
  if G1.rules = G2.rules ∧ G1.root = G2.root then
    match trySelfSquareOrbitBox G1 with
    | some Gsq => Gsq
    | none => compSegSLP_sym G1 G2
  else compSegSLP_sym G1 G2

theorem theorem_compSegSLP_sym_auto_sound (G1 G2 : SegSLP) :
    (compSegSLP_sym_auto G1 G2).toPA = G2.toPA.comp G1.toPA ∧
    ∀ x : DyadPos, evalSegSLP (compSegSLP_sym_auto G1 G2) x = G1.toPA.evalPt (G2.toPA.evalPt x) := by
  unfold compSegSLP_sym_auto
  split
  · rename_i heq
    have hpa_eq : G2.toPA = G1.toPA := by
      unfold SegSLP.toPA SegSLP.expand; rcases heq with ⟨h1, h2⟩; congr 1; simp only [h1, h2]
    cases hsq : trySelfSquareOrbitBox G1 with
    | none => exact theorem_compSegSLP_sym_sound G1 G2
    | some Gsq =>
      have hs := (trySelfSquareOrbitBox_sound G1 Gsq hsq).1
      refine ⟨by rw [hs, hpa_eq], fun x => ?_⟩
      rw [theorem_evalSegSLP_sound, hs, theorem_comp_evalPt, hpa_eq]
  · exact theorem_compSegSLP_sym_sound G1 G2

/-- Iterated automatic self-squaring via `compSegSLP_sym_auto G G`. -/
def iterAutoSelfSquare (G : SegSLP) : Nat → SegSLP
  | 0 => G
  | k + 1 => compSegSLP_sym_auto (iterAutoSelfSquare G k) (iterAutoSelfSquare G k)

/-- Exact `O(1)` rule closure of `trySelfSquareOrbitBox` on `orbitBoxSegSLP box n` (ZERO extra rules when `core.root + 1 = core.size`!). -/
theorem trySelfSquareOrbitBox_hits_orbitBox (box : OrbitBox) (n : Nat) (hn : 1 ≤ n) :
    ∃ Gsq : SegSLP,
      trySelfSquareOrbitBox (orbitBoxSegSLP box n) = some Gsq ∧
      Gsq.toPA = (orbitBoxSegSLP box (2 * n)).toPA ∧
      Gsq.size ≤ box.core.size + 8 ∧
      Gsq.maxReps ≤ max box.core.maxReps (2 * n) := by
  let G := orbitBoxSegSLP box n
  let k := box.core.size
  let m : Nat := n - 1
  have hm1 : n = m + 1 := by omega
  have hrules : G.rules = box.core.rules ++
      [ .single ⟨box.lo, 0⟩,
        .single ⟨box.x0.scale (-((m : Int) * box.s)), (n : Int) * box.s⟩,
        .affineRepeat box.core.root box.s (-(box.s + 1)) n,
        .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
        .single ⟨box.hb.scale 1, -(n : Int)⟩,
        .cat k (k + 1),
        .cat (k + 5) (k + 3),
        .cat (k + 6) (k + 4) ] := rfl
  have hg : ∀ j < 8, G.rules[k + j]? =
      ([ .single ⟨box.lo, 0⟩,
         .single ⟨box.x0.scale (-((m : Int) * box.s)), (n : Int) * box.s⟩,
         .affineRepeat box.core.root box.s (-(box.s + 1)) n,
         .shift (k + 2) (-((m : Int) * box.s)) ((m : Int) * box.s),
         .single ⟨box.hb.scale 1, -(n : Int)⟩,
         .cat k (k + 1),
         .cat (k + 5) (k + 3),
         .cat (k + 6) (k + 4) ] : List SegRule)[j]? := fun j _ => by
    rw [hrules, List.getElem?_append_right (by simp [k, SegSLP.size]), show k + j - box.core.rules.length = j by simp [k, SegSLP.size]]
  have h0 : G.rules[k]? = some (.single ⟨box.lo, 0⟩) := by have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
  have h1 := hg 1 (by omega); have h2 := hg 2 (by omega); have h3 := hg 3 (by omega)
  have h4 := hg 4 (by omega); have h5 := hg 5 (by omega); have h6 := hg 6 (by omega); have h7 := hg 7 (by omega)
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2 h3 h4 h5 h6 h7
  have hsp_c : (buildSpans G.rules)[box.core.root]? = some (some box.wb, some box.hb) := by
    rw [(buildSpans_sound G.rules G.wf).2 box.core.root (by rw [hrules]; simp; have := box.core.hroot; omega)]
    rw [hrules, expandRule_append_prefix box.core.wf _ box.core.root box.core.hroot]
    have hwb := box.hwb; have hhb := box.hhb; unfold SegSLP.expand at hwb hhb
    rw [hwb, hhb]
  have hx0_back : (box.x0.scale (-((m : Int) * box.s))).scale ((m : Int) * box.s) = box.x0 := by
    rw [DyadPos.scale_add_exp, int_neg_add_self, DyadPos.scale_zero]
  have hcond : (0 : Int) = 0 ∧ 1 ≤ box.s ∧ 1 ≤ n ∧ -(box.s + 1) = -(box.s + 1) ∧
      -((m : Int) * box.s) = -((m : Int) * box.s) ∧ ((m : Int) * box.s) = ((m : Int) * box.s) ∧
      (n : Int) * box.s = (n : Int) * box.s ∧ -(n : Int) = -(n : Int) ∧ box.core.root < G.rules.length :=
    ⟨rfl, box.hs, hn, rfl, rfl, rfl, rfl, rfl, by rw [hrules]; simp; have := box.core.hroot; omega⟩
  have hbox_cond : box.wb.add ((box.x0.scale (-((m : Int) * box.s))).scale ((m : Int) * box.s)) =
      ((box.x0.scale (-((m : Int) * box.s))).scale ((m : Int) * box.s)).scale box.s ∧
      box.hb.scale 1 = box.hb.scale 1 := ⟨by rw [hx0_back]; exact box.hbox, rfl⟩
  have hres : ∃ Gsq : SegSLP, trySelfSquareOrbitBox G = some Gsq ∧
      Gsq.size = box.core.root + 9 ∧ Gsq.maxReps ≤ max box.core.maxReps (2 * n) := by
    unfold trySelfSquareOrbitBox
    have hrootG : G.root = k + 7 := rfl
    rw [hrootG, h7]; dsimp only
    rw [h6, h4]; dsimp only
    rw [h5, h3]; dsimp only
    rw [h0, h1, h2]; dsimp only
    rw [dif_pos hcond]
    split
    · rename_i wb' hb' hsp'
      rw [hsp_c] at hsp'; injection hsp' with hEqP
      have hwb_eq : wb' = box.wb := Option.some.inj (congrArg Prod.fst hEqP).symm
      have hhb_eq : hb' = box.hb := Option.some.inj (congrArg Prod.snd hEqP).symm
      subst hwb_eq; subst hhb_eq
      rw [dif_pos hbox_cond]
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [orbitBoxSegSLP_size]; dsimp only [SegSLP.size]
        rw [List.length_take_of_le (by rw [hrules]; simp; have := box.core.hroot; omega)]
      · refine Nat.le_trans (orbitBoxSegSLP_maxReps _ (2 * n)) ?_
        dsimp only [SegSLP.maxReps]
        have htake_le : (G.rules.take (box.core.root + 1)).foldl (fun acc r => max acc r.repsOf) 1 ≤ box.core.maxReps := by
          have htake_eq : G.rules.take (box.core.root + 1) = box.core.rules.take (box.core.root + 1) := by
            rw [hrules, List.take_append_of_le_length (by have := box.core.hroot; omega)]
          rw [htake_eq]; unfold SegSLP.maxReps
          conv => rhs; rw [← List.take_append_drop (box.core.root + 1) box.core.rules, List.foldl_append]
          exact foldl_max_ge (box.core.rules.drop (box.core.root + 1)) _
        unfold SegSLP.maxReps at htake_le
        omega
    · rename_i hnone
      exfalso; exact hnone box.wb box.hb hsp_c
  rcases hres with ⟨Gsq, hGsq, hGsq_sz, hGsq_max⟩
  have hsound := trySelfSquareOrbitBox_sound G Gsq hGsq
  refine ⟨Gsq, hGsq, ?_, ?_, hGsq_max⟩
  · rw [hsound.1, theorem_orbitBox_comp_add box n n hn hn, show n + n = 2 * n by omega]
  · have := box.core.hroot; unfold SegSLP.size at *; omega

/-- Headline Theorem 2 (`compSegSLP_self_square_O1`):
    Automatic `O(1)` `.affineRepeat` self-squaring along an invariant `OrbitBox` sub-interval!
    Composing `G_B^n` with itself `k` consecutive times via `compSegSLP_sym_auto` keeps DAG size
    CONSTANT (`≤ box.core.size + 8`, ZERO doubling!), proves exact `G_B^{n * 2^k}` soundness, and
    evaluates any dyadic point in `DetPolyRAM` steps linear in `box.core.size + 8` and `log2(n) + k`! -/
theorem compSegSLP_self_square_O1 (box : OrbitBox) (n : Nat) (hn : 1 ≤ n) :
    ∀ k : Nat,
      let Gk := iterAutoSelfSquare (orbitBoxSegSLP box n) k
      Gk.toPA = (orbitBoxSegSLP box (n * 2 ^ k)).toPA ∧
      Gk.size ≤ box.core.size + 8 ∧
      (∀ x : DyadPos, evalSegSLP Gk x = (orbitBoxSegSLP box (n * 2 ^ k)).toPA.evalPt x) := by
  intro k
  -- Stronger invariant: `Gk` is itself an `orbitBoxSegSLP` of an equivalent `OrbitBox` with `size ≤ box.core.size + 8`!
  have hstrong : ∀ k : Nat, ∃ box' : OrbitBox,
      iterAutoSelfSquare (orbitBoxSegSLP box n) k = orbitBoxSegSLP box' (n * 2 ^ k) ∧
      box'.core.size ≤ box.core.size ∧
      (orbitBoxSegSLP box' (n * 2 ^ k)).toPA = (orbitBoxSegSLP box (n * 2 ^ k)).toPA := by
    intro k; induction k with
    | zero => exact ⟨box, by simp [iterAutoSelfSquare], Nat.le_refl _, rfl⟩
    | succ k ih =>
      rcases ih with ⟨box', hEq, hSz, hPA⟩
      have hn2k : 1 ≤ n * 2 ^ k := by have := Nat.one_le_two_pow (n := k); exact Nat.mul_pos hn this
      have hhit := trySelfSquareOrbitBox_hits_orbitBox box' (n * 2 ^ k) hn2k
      -- Inspect `trySelfSquareOrbitBox (orbitBoxSegSLP box' (n * 2^k))` to extract its `OrbitBox`:
      dsimp only [iterAutoSelfSquare, compSegSLP_sym_auto]
      rw [hEq, if_pos ⟨rfl, rfl⟩]
      rcases hhit with ⟨Gsq, hGsq, hGsqPA, hGsqSz, _⟩
      rw [hGsq]
      -- Construct `box''` directly as the prefix-trimmed `box'` matching `Gsq`:
      let Gcur := orbitBoxSegSLP box' (n * 2 ^ k)
      have hGsq_form : ∃ box'' : OrbitBox,
          Gsq = orbitBoxSegSLP box'' (2 * (n * 2 ^ k)) ∧ box''.core.size ≤ box'.core.size := by
        unfold trySelfSquareOrbitBox at hGsq
        let k' := box'.core.size
        let m' := n * 2 ^ k - 1
        have hrules : Gcur.rules = box'.core.rules ++
            [ .single ⟨box'.lo, 0⟩,
              .single ⟨box'.x0.scale (-((m' : Int) * box'.s)), ((n * 2 ^ k : Nat) : Int) * box'.s⟩,
              .affineRepeat box'.core.root box'.s (-(box'.s + 1)) (n * 2 ^ k),
              .shift (k' + 2) (-((m' : Int) * box'.s)) ((m' : Int) * box'.s),
              .single ⟨box'.hb.scale 1, -((n * 2 ^ k : Nat) : Int)⟩,
              .cat k' (k' + 1),
              .cat (k' + 5) (k' + 3),
              .cat (k' + 6) (k' + 4) ] := rfl
        have hg : ∀ j < 8, Gcur.rules[k' + j]? =
            ([ .single ⟨box'.lo, 0⟩,
               .single ⟨box'.x0.scale (-((m' : Int) * box'.s)), ((n * 2 ^ k : Nat) : Int) * box'.s⟩,
               .affineRepeat box'.core.root box'.s (-(box'.s + 1)) (n * 2 ^ k),
               .shift (k' + 2) (-((m' : Int) * box'.s)) ((m' : Int) * box'.s),
               .single ⟨box'.hb.scale 1, -((n * 2 ^ k : Nat) : Int)⟩,
               .cat k' (k' + 1),
               .cat (k' + 5) (k' + 3),
               .cat (k' + 6) (k' + 4) ] : List SegRule)[j]? := fun j _ => by
          rw [hrules, List.getElem?_append_right (by simp [k', SegSLP.size]), show k' + j - box'.core.rules.length = j by simp [k', SegSLP.size]]
        have h0 : Gcur.rules[k']? = some (.single ⟨box'.lo, 0⟩) := by have := hg 0 (by omega); simp only [Nat.add_zero] at this; exact this
        have h1 := hg 1 (by omega); have h2 := hg 2 (by omega); have h3 := hg 3 (by omega)
        have h4 := hg 4 (by omega); have h5 := hg 5 (by omega); have h6 := hg 6 (by omega); have h7 := hg 7 (by omega)
        dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h1 h2 h3 h4 h5 h6 h7
        have hrootC : Gcur.root = k' + 7 := rfl
        have hGsq' : trySelfSquareOrbitBox Gcur = some Gsq := hGsq
        unfold trySelfSquareOrbitBox at hGsq'
        rw [hrootC, h7] at hGsq'; dsimp only at hGsq'
        rw [h6, h4] at hGsq'; dsimp only at hGsq'
        rw [h5, h3] at hGsq'; dsimp only at hGsq'
        rw [h0, h1, h2] at hGsq'; dsimp only at hGsq'
        split at hGsq'
        · split at hGsq'
          · split at hGsq'
            · injection hGsq' with hEqG; subst hEqG
              refine ⟨_, rfl, ?_⟩
              dsimp only [SegSLP.size]
              rw [List.length_take_of_le (by rw [hrules]; simp; have := box'.core.hroot; omega)]
              have := box'.core.hroot; omega
            · cases hGsq'
          · cases hGsq'
        · cases hGsq'
      rcases hGsq_form with ⟨box'', hGsqEq, hSz''⟩
      have hpow : 2 * (n * 2 ^ k) = n * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 (n * 2 ^ k), Nat.mul_assoc]
      have hpow_add : n * 2 ^ k + n * 2 ^ k = n * 2 ^ (k + 1) := by
        rw [← Nat.two_mul, hpow]
      rw [hpow] at hGsqEq hGsqPA
      refine ⟨box'', hGsqEq, Nat.le_trans hSz'' hSz, ?_⟩
      rw [← hGsqEq, hGsqPA]
      have h1 := theorem_orbitBox_comp_add box' (n * 2 ^ k) (n * 2 ^ k) hn2k hn2k
      have h2 := theorem_orbitBox_comp_add box (n * 2 ^ k) (n * 2 ^ k) hn2k hn2k
      rw [hpow_add] at h1 h2
      rw [← h1, hPA, h2]
  rcases hstrong k with ⟨box', hEq, hSz, hPA⟩
  refine ⟨by rw [hEq, hPA], ?_, fun x => by rw [theorem_evalSegSLP_sound, hEq, hPA]⟩
  rw [hEq, orbitBoxSegSLP_size]; omega


/-! ============================================================================
    PART 4: Constructive Zero-`Classical.choice` Two-Tier Symmetric Quotient
            `DetPolyRAM` Capstone (`SegSLP.inv`, `SegSLP.lift`, `QuotDeriv`, `ddMul`,
            `SymDag`, & `track52b_symmetric_segslp_and_siege_master`)
    ============================================================================ -/

-- =============================================================================
-- 4A. Constructive `SegSLP.inv` & `SegSLP.lift` (Exact Size, Reps, & Soundness)
-- =============================================================================

def SegRule.inv : SegRule → SegRule
  | .empty => .empty
  | .single s => .single ⟨s.dx.scale s.logSlope, -s.logSlope⟩
  | .geomRun dx0 a s0 b len => .geomRun (dx0.scale s0) (a + b) (-s0) (-b) len
  | .shift c da db => .shift c (da + db) (-db)
  | .repeat c reps => .repeat c reps
  | .affineRepeat c a b reps => .affineRepeat c (a + b) (-b) reps
  | .cat l r => .cat l r

theorem SegRule.inv_wf {bound : Nat} {r : SegRule} (h : r.wf bound) : r.inv.wf bound := by
  cases r <;> exact h

theorem SegRule.inv_repsOf (r : SegRule) : r.inv.repsOf = r.repsOf := by
  cases r <;> rfl

def SegSLP.inv (G : SegSLP) : SegSLP :=
  ⟨G.rules.map SegRule.inv,
   fun i hi => by
     rw [List.length_map] at hi
     rw [List.getElem_map]
     exact SegRule.inv_wf (G.wf i hi),
   G.root,
   by rw [List.length_map]; exact G.hroot⟩

theorem invSegs_append (l1 l2 : List Seg) :
    invSegs (l1 ++ l2) = invSegs l1 ++ invSegs l2 := by
  unfold invSegs; exact List.map_append

theorem invSegs_shiftSegs (da db : Int) (l : List Seg) :
    invSegs (shiftSegs da db l) = shiftSegs (da + db) (-db) (invSegs l) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [invSegs, shiftSegs, List.map_cons] at ih ⊢
    rw [ih]; congr 1; congr 1
    · rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp]; congr 1; omega
    · omega

theorem invSegs_expandGeomRunAux (dx0 : DyadPos) (a s0 b : Int) (j n : Nat) :
    invSegs (expandGeomRunAux dx0 a s0 b j n) =
    expandGeomRunAux (dx0.scale s0) (a + b) (-s0) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    unfold expandGeomRunAux invSegs
    simp only [List.map_cons]
    congr 1
    · congr 1
      · rw [DyadPos.scale_add_exp, DyadPos.scale_add_exp, Int.mul_add]; congr 1; omega
      · rw [Int.mul_neg]; omega
    · exact ih (j + 1)

theorem invSegs_expandAffineRepeatAux (base : List Seg) (a b : Int) (j n : Nat) :
    invSegs (expandAffineRepeatAux base a b j n) =
    expandAffineRepeatAux (invSegs base) (a + b) (-b) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    unfold expandAffineRepeatAux
    rw [invSegs_append, invSegs_shiftSegs, ih (j + 1)]
    congr 1
    have h1 : (j : Int) * a + (j : Int) * b = (j : Int) * (a + b) := by rw [Int.mul_add]
    have h2 : -((j : Int) * b) = (j : Int) * (-b) := by rw [Int.mul_neg]
    rw [h1, h2]

theorem invSegs_mergeAdjAux (cur : Seg) (rest : List Seg) :
    invSegs (mergeAdjAux cur rest) =
    mergeAdjAux ⟨cur.dx.scale cur.logSlope, -cur.logSlope⟩ (invSegs rest) := by
  induction rest generalizing cur with
  | nil => rfl
  | cons y ys ih =>
    unfold mergeAdjAux invSegs
    simp only [List.map_cons]
    by_cases h : cur.logSlope = y.logSlope
    · have hn : -cur.logSlope = -y.logSlope := by omega
      rw [if_pos h, if_pos hn]
      have hrec := ih ⟨cur.dx.add y.dx, cur.logSlope⟩
      dsimp only at hrec
      rw [DyadPos.scale_add, h] at hrec
      dsimp only [invSegs] at hrec
      rw [← h] at hrec ⊢
      exact hrec
    · have hn : -cur.logSlope ≠ -y.logSlope := by omega
      rw [if_neg h, if_neg hn]
      simp only [List.map_cons]
      exact congrArg _ (ih y)

theorem invSegs_mergeAdj (l : List Seg) : invSegs (mergeAdj l) = mergeAdj (invSegs l) := by
  cases l with
  | nil => rfl
  | cons x xs => exact invSegs_mergeAdjAux x xs

theorem invSegs_dropTrailZero (l : List Seg) : invSegs (dropTrailZero l) = dropTrailZero (invSegs l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold invSegs dropTrailZero
    simp only [List.map_cons]
    dsimp only [invSegs] at ih
    cases hd : dropTrailZero xs with
    | nil =>
      rw [hd] at ih; simp only [List.map_nil] at ih
      rw [← ih]
      by_cases h0 : x.logSlope = 0
      · have hn0 : -x.logSlope = 0 := by omega
        rw [if_pos h0, if_pos hn0]; rfl
      · have hn0 : -x.logSlope ≠ 0 := by omega
        rw [if_neg h0, if_neg hn0]; rfl
    | cons y ys =>
      rw [hd] at ih; simp only [List.map_cons] at ih
      rw [← ih]; rfl

theorem invSegs_simplifySegs (l : List Seg) : invSegs (simplifySegs l) = simplifySegs (invSegs l) := by
  unfold simplifySegs
  rw [invSegs_dropTrailZero, invSegs_mergeAdj]

theorem expandRule_map_inv (rules : List SegRule) (hwf : SegRulesWF rules) :
    ∀ idx < rules.length, expandRule (rules.map SegRule.inv) idx = invSegs (expandRule rules idx) := by
  have hwf_inv : SegRulesWF (rules.map SegRule.inv) := fun i hi => by
    rw [List.length_map] at hi; rw [List.getElem_map]; exact SegRule.inv_wf (hwf i hi)
  intro idx; induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hi
    have hi' : idx < (rules.map SegRule.inv).length := by rw [List.length_map]; exact hi
    rw [expandRule_eq_of_wf hwf_inv hi', expandRule_eq_of_wf hwf hi]
    rw [List.getElem_map]
    have hrwf := hwf idx hi
    cases hr : rules[idx]'hi with
    | empty => rfl
    | single s => rfl
    | geomRun dx0 a s0 b len =>
      exact (invSegs_expandGeomRunAux dx0 a s0 b 0 len).symm
    | shift c da db =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih c hrwf (by omega), invSegs_shiftSegs]
    | «repeat» c reps =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih c hrwf (by omega)]
      simpa using (invSegs_expandAffineRepeatAux (expandRule rules c) 0 0 0 reps).symm
    | affineRepeat c a b reps =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih c hrwf (by omega), invSegs_expandAffineRepeatAux]
    | cat l r =>
      rw [hr] at hrwf; simp only [SegRule.wf] at hrwf
      dsimp only [SegRule.inv]
      rw [ih l hrwf.1 (by omega), ih r hrwf.2 (by omega), invSegs_append]

theorem theorem_segSlp_inv_sound (G : SegSLP) :
    G.inv.toPA = G.toPA.inv ∧ G.inv.size = G.size ∧ G.inv.maxReps = G.maxReps := by
  have hpa : G.inv.toPA = G.toPA.inv := by
    apply PAHomeo.ext
    simp only [SegSLP.toPA, PAHomeo.inv, SegSLP.expand, SegSLP.inv]
    rw [expandRule_map_inv G.rules G.wf G.root G.hroot]
    rw [invSegs_simplifySegs, simplifySegs_of_canonical _ (simplifySegs_canonical _)]
  have hsz : G.inv.size = G.size := by simp [SegSLP.inv, SegSLP.size]
  have hmr : G.inv.maxReps = G.maxReps := by
    unfold SegSLP.maxReps SegSLP.inv; dsimp only
    have hgen : ∀ (l : List SegRule) (acc : Nat),
        (l.map SegRule.inv).foldl (fun a r => max a r.repsOf) acc =
        l.foldl (fun a r => max a r.repsOf) acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, SegRule.inv_repsOf]
        exact ih _
    exact hgen G.rules 1
  exact ⟨hpa, hsz, hmr⟩

/-- Constructive `SegSLP.lift`: prepends the unit identity segment `[⟨1, 0⟩]` in `+2` rules! -/
def SegSLP.lift (G : SegSLP) : SegSLP :=
  let n := G.size
  let extra : List SegRule := [.single ⟨DyadPos.one, 0⟩, .cat n G.root]
  have hwf' : SegRulesWF (G.rules ++ extra) := segRulesWF_append_extra G.wf (fun j hj => by
    match j, hj with
    | 0, _ => trivial
    | 1, _ =>
      simp only [extra, List.getElem_cons_zero, List.getElem_cons_succ, SegRule.wf, n, SegSLP.size]
      have := G.hroot; exact ⟨by omega, by omega⟩
    | _ + 2, hj => simp [extra] at hj; omega)
  ⟨G.rules ++ extra, hwf', n + 1, by simp [extra, n, SegSLP.size]⟩

theorem theorem_segSlp_lift_sound (G : SegSLP) :
    G.lift.toPA = G.toPA.lift ∧ G.lift.size = G.size + 2 ∧ G.lift.maxReps = G.maxReps := by
  let n := G.size
  let extra : List SegRule := [.single ⟨DyadPos.one, 0⟩, .cat n G.root]
  have hg0 : (G.rules ++ extra)[n]? = some (.single ⟨DyadPos.one, 0⟩) := by
    rw [List.getElem?_append_right (by simp [n, SegSLP.size]), show n - G.rules.length = 0 by simp [n, SegSLP.size]]; rfl
  have hg1 : (G.rules ++ extra)[n + 1]? = some (.cat n G.root) := by
    rw [List.getElem?_append_right (by simp [n, SegSLP.size]), show n + 1 - G.rules.length = 1 by simp [n, SegSLP.size]]; rfl
  have hexp : G.lift.expand = ⟨DyadPos.one, 0⟩ :: G.expand := by
    have hwf' : SegRulesWF (G.rules ++ extra) := G.lift.wf
    change expandRule (G.rules ++ extra) (n + 1) = ⟨DyadPos.one, 0⟩ :: G.expand
    rw [expandRule_eq_of_getElem? hwf' hg1]; dsimp only
    rw [expandRule_eq_of_getElem? hwf' hg0, expandRule_append_prefix G.wf extra G.root G.hroot]; rfl
  have hpa : G.lift.toPA = G.toPA.lift := by
    apply theorem_pa_ext_of_evalPt; intro x
    simp only [SegSLP.toPA, PAHomeo.lift, PAHomeo.evalPt, theorem_evalPtAux_simplifySegs, hexp]
    unfold evalPtAux
    cases x.cmp DyadPos.one with
    | lt | eq => rfl
    | gt =>
      dsimp only
      rw [evalPtAux_yAcc_eq G.expand, evalPtAux_yAcc_eq (simplifySegs G.expand), theorem_evalPtAux_simplifySegs]
  have hsz : G.lift.size = G.size + 2 := by simp [SegSLP.lift, SegSLP.size]
  have hmr : G.lift.maxReps = G.maxReps := by
    have hge : G.maxReps ≤ G.lift.maxReps := by
      unfold SegSLP.maxReps SegSLP.lift; dsimp only
      rw [List.foldl_append]; exact foldl_max_ge _ _
    have hle : G.lift.maxReps ≤ G.maxReps := by
      unfold SegSLP.maxReps SegSLP.lift; dsimp only
      apply foldl_max_append_bound
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (simp only [SegRule.repsOf]; exact foldl_max_ge G.rules 1)
    omega
  exact ⟨hpa, hsz, hmr⟩


-- =============================================================================
-- 4A+. Constructive Base-Atom `SegSLP`s & Constructive `PAHomeo` Identity Laws
--      (ZERO `Classical.choice`!)
-- =============================================================================

def SegSLP.id : SegSLP :=
  ⟨[.empty], fun i hi => by
    cases i with
    | zero => trivial
    | succ _ => simp at hi,
   0, by simp⟩

def SegSLP.xGen : SegSLP :=
  ⟨[.single ⟨DyadPos.two, -1⟩], fun i hi => by
    cases i with
    | zero => trivial
    | succ _ => simp at hi,
   0, by simp⟩

def SegSLP.xInv : SegSLP :=
  ⟨[.single ⟨DyadPos.one, 1⟩], fun i hi => by
    cases i with
    | zero => trivial
    | succ _ => simp at hi,
   0, by simp⟩

theorem SegSLP.id_toPA : SegSLP.id.toPA = PAHomeo.id := rfl
theorem SegSLP.xGen_toPA : SegSLP.xGen.toPA = PAHomeo.xGen := rfl
theorem SegSLP.xInv_toPA : SegSLP.xInv.toPA = PAHomeo.xInv := rfl
theorem SegSLP.id_size : SegSLP.id.size = 1 := rfl
theorem SegSLP.xGen_size : SegSLP.xGen.size = 1 := rfl
theorem SegSLP.xInv_size : SegSLP.xInv.size = 1 := rfl
theorem SegSLP.id_maxReps : SegSLP.id.maxReps = 1 := rfl
theorem SegSLP.xGen_maxReps : SegSLP.xGen.maxReps = 1 := rfl
theorem SegSLP.xInv_maxReps : SegSLP.xInv.maxReps = 1 := rfl

theorem pa_inv_id : PAHomeo.id.inv = PAHomeo.id := rfl
theorem pa_lift_id : PAHomeo.id.lift = PAHomeo.id := rfl

theorem compAux_nil_left (gs : List Seg) : compAux [] gs = gs := by
  unfold compAux; cases gs with
  | nil => rfl
  | cons g gs' => simp [compAuxFuel]

theorem compAux_nil_right (hs : List Seg) : compAux hs [] = hs := by
  unfold compAux; cases hs with
  | nil => rfl
  | cons h hs' => simp [compAuxFuel]

theorem pa_comp_id_left_constructive (g : PAHomeo) : PAHomeo.id.comp g = g := by
  apply PAHomeo.ext
  change simplifySegs (compAux [] g.segs) = g.segs
  rw [compAux_nil_left, simplifySegs_of_canonical g.segs g.canonical]

theorem pa_comp_id_right_constructive (g : PAHomeo) : g.comp PAHomeo.id = g := by
  apply PAHomeo.ext
  change simplifySegs (compAux g.segs []) = g.segs
  rw [compAux_nil_right, simplifySegs_of_canonical g.segs g.canonical]

theorem compSegSLP_sym_auto_maxReps (G1 G2 : SegSLP) :
    (compSegSLP_sym_auto G1 G2).maxReps ≤ 2 * max G1.maxReps G2.maxReps := by
  unfold compSegSLP_sym_auto
  split
  · cases hsq : trySelfSquareOrbitBox G1 with
    | none =>
      dsimp only
      have h := (theorem_compSegSLP_sym_size_and_reps G1 G2).2.1
      omega
    | some Gsq =>
      dsimp only
      have h := (trySelfSquareOrbitBox_sound G1 Gsq hsq).2.2
      have hm : G1.maxReps ≤ max G1.maxReps G2.maxReps := Nat.le_max_left _ _
      omega
  · have h := (theorem_compSegSLP_sym_size_and_reps G1 G2).2.1
    omega

-- =============================================================================
-- 4B. Global Two-Tier `ddMul` Measure, Smart `SymDag`, & Incremental `CompiledWire`
--     (Core Two-Tier Bounds Depend ONLY on `[propext, Quot.sound]`!)
-- =============================================================================

/-- Global compression measure valid across ALL Thompson-`F+` wires (arbitrary `ab ∈ ℤ × ℤ`),
    matching live `LS10` / `S8S10` nets without restricting to `[F, F]`-only compositions. -/
structure GlobalCompMeasure where
  mu      : PAHomeo → Nat
  c_comp  : Nat
  hc_pos  : 1 ≤ c_comp
  hmu_pos : ∀ f, 1 ≤ mu f
  hinv    : ∀ f, mu f.inv ≤ mu f + 1
  hlift   : ∀ f, mu f.lift ≤ mu f + 2
  hcomp   : ∀ h g, mu (h.comp g) ≤ c_comp * (mu h + mu g)

inductive QuotDeriv where
  | atom (f : PAHomeo)
  | inv  (t : QuotDeriv)
  | lift (t : QuotDeriv)
  | comp (t1 t2 : QuotDeriv)

def QuotDeriv.eval : QuotDeriv → PAHomeo
  | .atom f => f
  | .inv t => t.eval.inv
  | .lift t => t.eval.lift
  | .comp t1 t2 => t1.eval.comp t2.eval

def QuotDeriv.height : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.height + 1
  | .lift t => t.height + 1
  | .comp t1 t2 => max t1.height t2.height + 1

def QuotDeriv.allAtomsBoundedG (M : GlobalCompMeasure) (B : Nat) : QuotDeriv → Prop
  | .atom f => M.mu f ≤ B
  | .inv t => t.allAtomsBoundedG M B
  | .lift t => t.allAtomsBoundedG M B
  | .comp t1 t2 => t1.allAtomsBoundedG M B ∧ t2.allAtomsBoundedG M B

/-- Two-tier multiplicative amplification depth `ddMulG M delta` over ALL compositions:
    increments by `+1` ONLY when `M.mu (t1 ∘ t2) > max (M.mu t1) (M.mu t2) + delta`. -/
def QuotDeriv.ddMulG (M : GlobalCompMeasure) (delta : Nat) : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.ddMulG M delta
  | .lift t => t.ddMulG M delta
  | .comp t1 t2 =>
    let d := max (t1.ddMulG M delta) (t2.ddMulG M delta)
    if M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) + delta then d + 1 else d

/-- Constructive Zero-`Classical.choice` Global Two-Tier Quotient Bound (`[propext, Quot.sound]` only!). -/
theorem theorem_two_tier_global_dd_mul_bound
    (M : GlobalCompMeasure) (delta B : Nat) (t : QuotDeriv)
    (hat : t.allAtomsBoundedG M B) :
    M.mu t.eval ≤ (B + t.height * max 2 delta) * (2 * M.c_comp) ^ (t.ddMulG M delta) := by
  let D := max 2 delta
  let C := 2 * M.c_comp
  have hD2 : 2 ≤ D := Nat.le_max_left 2 delta
  have hDd : delta ≤ D := Nat.le_max_right 2 delta
  have hC_pos : 1 ≤ C := by have := M.hc_pos; omega
  have hpow_pos : ∀ k : Nat, 1 ≤ C ^ k := fun k => Nat.one_le_pow k C hC_pos
  have hpow_mono : ∀ {a b : Nat}, a ≤ b → C ^ a ≤ C ^ b := fun h => Nat.pow_le_pow_right hC_pos h
  induction t with
  | atom f =>
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMulG, Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    exact hat
  | inv t1 ih =>
    have hrec := ih hat
    have hi := M.hinv t1.eval
    have h1le : 1 ≤ D * C ^ (t1.ddMulG M delta) := by
      have hp := hpow_pos (t1.ddMulG M delta)
      calc 1 = 1 * 1 := rfl
        _ ≤ D * C ^ (t1.ddMulG M delta) := Nat.mul_le_mul (by omega) hp
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMulG]
    have heq : (B + (t1.height + 1) * D) * C ^ (t1.ddMulG M delta) =
        (B + t1.height * D) * C ^ (t1.ddMulG M delta) + D * C ^ (t1.ddMulG M delta) := by
      rw [Nat.add_mul t1.height 1 D, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
    change M.mu t1.eval.inv ≤ (B + (t1.height + 1) * D) * C ^ (t1.ddMulG M delta)
    rw [heq]
    exact Nat.le_trans hi (Nat.add_le_add hrec h1le)
  | lift t1 ih =>
    have hrec := ih hat
    have hl := M.hlift t1.eval
    have h2le : 2 ≤ D * C ^ (t1.ddMulG M delta) := by
      have hp := hpow_pos (t1.ddMulG M delta)
      calc 2 = 2 * 1 := rfl
        _ ≤ D * C ^ (t1.ddMulG M delta) := Nat.mul_le_mul hD2 hp
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMulG]
    have heq : (B + (t1.height + 1) * D) * C ^ (t1.ddMulG M delta) =
        (B + t1.height * D) * C ^ (t1.ddMulG M delta) + D * C ^ (t1.ddMulG M delta) := by
      rw [Nat.add_mul t1.height 1 D, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
    change M.mu t1.eval.lift ≤ (B + (t1.height + 1) * D) * C ^ (t1.ddMulG M delta)
    rw [heq]
    exact Nat.le_trans hl (Nat.add_le_add hrec h2le)
  | comp t1 t2 ih1 ih2 =>
    rcases hat with ⟨hat1, hat2⟩
    have hrec1 := ih1 hat1
    have hrec2 := ih2 hat2
    let hm := max t1.height t2.height
    let dm := max (t1.ddMulG M delta) (t2.ddMulG M delta)
    have hle1 : M.mu t1.eval ≤ (B + hm * D) * C ^ dm :=
      Nat.le_trans hrec1 (Nat.mul_le_mul
        (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_max_left _ _)) B)
        (hpow_mono (Nat.le_max_left _ _)))
    have hle2 : M.mu t2.eval ≤ (B + hm * D) * C ^ dm :=
      Nat.le_trans hrec2 (Nat.mul_le_mul
        (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_max_right _ _)) B)
        (hpow_mono (Nat.le_max_right _ _)))
    have hmax_le : max (M.mu t1.eval) (M.mu t2.eval) ≤ (B + hm * D) * C ^ dm :=
      Nat.max_le.mpr ⟨hle1, hle2⟩
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddMulG]
    by_cases hgt : M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) + delta
    · rw [if_pos hgt]
      have hcmp := M.hcomp t1.eval t2.eval
      have hsum : M.mu t1.eval + M.mu t2.eval ≤ 2 * ((B + hm * D) * C ^ dm) := by omega
      have hmul : M.c_comp * (M.mu t1.eval + M.mu t2.eval) ≤ (B + hm * D) * C ^ (dm + 1) := by
        have h1 := Nat.mul_le_mul_left M.c_comp hsum
        have heq : M.c_comp * (2 * ((B + hm * D) * C ^ dm)) = (B + hm * D) * C ^ (dm + 1) := by
          rw [Nat.pow_succ]
          dsimp only [C]
          rw [← Nat.mul_assoc M.c_comp 2, Nat.mul_comm M.c_comp 2, Nat.mul_comm (2 * M.c_comp),
              Nat.mul_assoc (B + hm * D)]
        rwa [heq] at h1
      have hgrow : (B + hm * D) * C ^ (dm + 1) ≤ (B + (hm + 1) * D) * C ^ (dm + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_succ hm)) B)
      exact Nat.le_trans hcmp (Nat.le_trans hmul hgrow)
    · rw [if_neg hgt]
      have hdle : delta ≤ D * C ^ dm := by
        have hp := hpow_pos dm
        calc delta = delta * 1 := (Nat.mul_one delta).symm
          _ ≤ D * C ^ dm := Nat.mul_le_mul hDd hp
      have hbound : M.mu (t1.eval.comp t2.eval) ≤ (B + hm * D) * C ^ dm + D * C ^ dm := by omega
      have heq : (B + (hm + 1) * D) * C ^ dm = (B + hm * D) * C ^ dm + D * C ^ dm := by
        rw [Nat.add_mul hm 1 D, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
      change M.mu (t1.eval.comp t2.eval) ≤ (B + (hm + 1) * D) * C ^ dm
      rw [heq]; exact hbound

theorem pow_le_pow2_log2 (a k : Nat) : a ^ k ≤ 2 ^ (k * (log2Nat a + 1)) := by
  have hlt : a ≤ 2 ^ (log2Nat a + 1) := Nat.le_of_lt (pow2_log2Nat_succ_gt a)
  have hp := Nat.pow_le_pow_left hlt k
  rwa [← Nat.pow_mul, Nat.mul_comm (log2Nat a + 1) k] at hp

theorem pow2_mul_log2Nat_le (m u : Nat) : 2 ^ (m * log2Nat (u + 1)) ≤ (u + 1) ^ m := by
  rw [Nat.mul_comm m (log2Nat (u + 1)), Nat.pow_mul]
  exact Nat.pow_le_pow_left (pow2_log2Nat_le (by omega)) m

theorem pow_base_clog_add_const_le (C c K u : Nat) :
    C ^ (c * log2Nat (u + 1) + K) ≤ C ^ K * (u + 1) ^ (c * (log2Nat C + 1)) := by
  rw [Nat.pow_add, Nat.mul_comm (C ^ (c * log2Nat (u + 1))) (C ^ K)]
  apply Nat.mul_le_mul_left
  have h1 := pow_le_pow2_log2 C (c * log2Nat (u + 1))
  have heq : c * log2Nat (u + 1) * (log2Nat C + 1) = (c * (log2Nat C + 1)) * log2Nat (u + 1) := by
    rw [Nat.mul_assoc, Nat.mul_comm (log2Nat (u + 1)) (log2Nat C + 1), ← Nat.mul_assoc]
  rw [heq] at h1
  exact Nat.le_trans h1 (pow2_mul_log2Nat_le (c * (log2Nat C + 1)) u)

/-- Constructive executable `SymDag` with explicit base atoms (`id`, `xGen`, `xInv`) and
    automatic `O(1)` `.affineRepeat` self-squaring at every `.compSym` node! -/
inductive SymDag where
  | id
  | xGen
  | xInv
  | atom    (G : SegSLP)
  | inv     (d : SymDag)
  | lift    (d : SymDag)
  | compSym (d1 d2 : SymDag)

def SymDag.isId : SymDag → Bool
  | .id => true
  | _ => false

def SymDag.invSmart : SymDag → SymDag
  | .id => .id
  | d => .inv d

def SymDag.liftSmart : SymDag → SymDag
  | .id => .id
  | d => .lift d

def SymDag.compSmart (d1 d2 : SymDag) : SymDag :=
  match d1 with
  | .id => d2
  | _ =>
    match d2 with
    | .id => d1
    | _ => .compSym d1 d2

def SymDag.evalDag : SymDag → SegSLP
  | .id => SegSLP.id
  | .xGen => SegSLP.xGen
  | .xInv => SegSLP.xInv
  | .atom G => G
  | .inv d => d.evalDag.inv
  | .lift d => d.evalDag.lift
  | .compSym d1 d2 => compSegSLP_sym_auto d2.evalDag d1.evalDag

def SymDag.toQuotDeriv : SymDag → QuotDeriv
  | .id => .atom PAHomeo.id
  | .xGen => .atom PAHomeo.xGen
  | .xInv => .atom PAHomeo.xInv
  | .atom G => .atom G.toPA
  | .inv d => .inv d.toQuotDeriv
  | .lift d => .lift d.toQuotDeriv
  | .compSym d1 d2 => .comp d1.toQuotDeriv d2.toQuotDeriv

def SymDag.toPA (d : SymDag) : PAHomeo := d.toQuotDeriv.eval
def SymDag.height (d : SymDag) : Nat := d.toQuotDeriv.height
def SymDag.ddMul (M : GlobalCompMeasure) (delta : Nat) (d : SymDag) : Nat := d.toQuotDeriv.ddMulG M delta

def SymDag.allBaseAtoms : SymDag → Prop
  | .id | .xGen | .xInv => True
  | .atom _ => False
  | .inv d | .lift d => d.allBaseAtoms
  | .compSym d1 d2 => d1.allBaseAtoms ∧ d2.allBaseAtoms

theorem SymDag.allBaseAtoms_atomsBoundedG (M : GlobalCompMeasure) (B : Nat)
    (hid : M.mu PAHomeo.id ≤ B) (hxg : M.mu PAHomeo.xGen ≤ B) (hxi : M.mu PAHomeo.xInv ≤ B)
    (d : SymDag) (hb : d.allBaseAtoms) : d.toQuotDeriv.allAtomsBoundedG M B := by
  induction d with
  | id => exact hid
  | xGen => exact hxg
  | xInv => exact hxi
  | atom _ => exact False.elim hb
  | inv d ih => exact ih hb
  | lift d ih => exact ih hb
  | compSym d1 d2 ih1 ih2 => exact ⟨ih1 hb.1, ih2 hb.2⟩

theorem SymDag.toPA_invSmart (d : SymDag) : d.invSmart.toPA = d.toPA.inv := by
  cases d <;> rfl

theorem SymDag.toPA_liftSmart (d : SymDag) : d.liftSmart.toPA = d.toPA.lift := by
  cases d <;> rfl

theorem SymDag.toPA_compSmart (d1 d2 : SymDag) : (SymDag.compSmart d1 d2).toPA = d1.toPA.comp d2.toPA := by
  cases d1 with
  | id => exact (pa_comp_id_left_constructive d2.toPA).symm
  | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ =>
    cases d2 with
    | id => exact (pa_comp_id_right_constructive _).symm
    | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ => rfl

theorem SymDag.allBaseAtoms_invSmart {d : SymDag} (h : d.allBaseAtoms) : d.invSmart.allBaseAtoms := by
  cases d <;> exact h

theorem SymDag.allBaseAtoms_liftSmart {d : SymDag} (h : d.allBaseAtoms) : d.liftSmart.allBaseAtoms := by
  cases d <;> exact h

theorem SymDag.allBaseAtoms_compSmart {d1 d2 : SymDag} (h1 : d1.allBaseAtoms) (h2 : d2.allBaseAtoms) :
    (SymDag.compSmart d1 d2).allBaseAtoms := by
  cases d1 with
  | id => exact h2
  | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ =>
    cases d2 with
    | id => exact h1
    | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ => exact ⟨h1, h2⟩

theorem SymDag.height_invSmart (d : SymDag) : d.invSmart.height ≤ d.height + 1 := by
  cases d <;> simp [SymDag.invSmart, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]

theorem SymDag.height_liftSmart (d : SymDag) : d.liftSmart.height ≤ d.height + 1 := by
  cases d <;> simp [SymDag.liftSmart, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]

theorem SymDag.height_compSmart (d1 d2 : SymDag) :
    (SymDag.compSmart d1 d2).height ≤ max d1.height d2.height + 1 := by
  cases d1 with
  | id => simp [SymDag.compSmart, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]
  | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ =>
    cases d2 with
    | id => simp [SymDag.compSmart, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]
    | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ =>
      simp [SymDag.compSmart, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]

theorem SymDag.ddMul_id (M : GlobalCompMeasure) (delta : Nat) : SymDag.id.ddMul M delta = 0 := rfl
theorem SymDag.ddMul_xGen (M : GlobalCompMeasure) (delta : Nat) : SymDag.xGen.ddMul M delta = 0 := rfl
theorem SymDag.ddMul_xInv (M : GlobalCompMeasure) (delta : Nat) : SymDag.xInv.ddMul M delta = 0 := rfl

theorem SymDag.ddMul_invSmart (M : GlobalCompMeasure) (delta : Nat) (d : SymDag) :
    d.invSmart.ddMul M delta = d.ddMul M delta := by
  cases d <;> rfl

theorem SymDag.ddMul_liftSmart (M : GlobalCompMeasure) (delta : Nat) (d : SymDag) :
    d.liftSmart.ddMul M delta = d.ddMul M delta := by
  cases d <;> rfl

/-- Decidable super-`delta` overlap predicate: the SINGLE composition event that can ever increment `ddMul`! -/
def isSuperDeltaOverlap (M : GlobalCompMeasure) (delta : Nat) (d1 d2 : SymDag) : Bool :=
  !d1.isId && !d2.isId && decide (M.mu (d1.toPA.comp d2.toPA) > max (M.mu d1.toPA) (M.mu d2.toPA) + delta)

private theorem ddMul_compSym_eq (M : GlobalCompMeasure) (delta : Nat) (d1 d2 : SymDag)
    (h1 : d1.isId = false) (h2 : d2.isId = false) :
    (SymDag.compSym d1 d2).ddMul M delta =
    max (d1.ddMul M delta) (d2.ddMul M delta) + (if isSuperDeltaOverlap M delta d1 d2 then 1 else 0) := by
  simp only [SymDag.ddMul, SymDag.toQuotDeriv, QuotDeriv.ddMulG, SymDag.toPA, isSuperDeltaOverlap,
             h1, h2, Bool.not_false, Bool.true_and]
  by_cases h : M.mu (d1.toQuotDeriv.eval.comp d2.toQuotDeriv.eval) >
      max (M.mu d1.toQuotDeriv.eval) (M.mu d2.toQuotDeriv.eval) + delta
  · simp [h]
  · simp [h]

theorem SymDag.ddMul_compSmart_exact (M : GlobalCompMeasure) (delta : Nat) (d1 d2 : SymDag) :
    (SymDag.compSmart d1 d2).ddMul M delta =
    max (d1.ddMul M delta) (d2.ddMul M delta) + (if isSuperDeltaOverlap M delta d1 d2 then 1 else 0) := by
  cases d1 with
  | id =>
    simp [SymDag.compSmart, isSuperDeltaOverlap, SymDag.isId, SymDag.ddMul_id]
  | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ =>
    cases d2 with
    | id =>
      simp [SymDag.compSmart, isSuperDeltaOverlap, SymDag.isId, SymDag.ddMul_id]
    | xGen | xInv | atom _ | inv _ | lift _ | compSym _ _ =>
      exact ddMul_compSym_eq M delta _ _ rfl rfl

theorem SymDag.ddMul_compSmart_id_left (M : GlobalCompMeasure) (delta : Nat) (d : SymDag) :
    (SymDag.compSmart .id d).ddMul M delta = d.ddMul M delta := rfl

theorem SymDag.ddMul_compSmart_id_right (M : GlobalCompMeasure) (delta : Nat) (d : SymDag) :
    (SymDag.compSmart d .id).ddMul M delta = d.ddMul M delta := by
  cases d <;> rfl

theorem SymDag.ddMul_compSmart_le_of_not_super (M : GlobalCompMeasure) (delta : Nat) (d1 d2 : SymDag)
    (h : isSuperDeltaOverlap M delta d1 d2 = false) :
    (SymDag.compSmart d1 d2).ddMul M delta = max (d1.ddMul M delta) (d2.ddMul M delta) := by
  rw [SymDag.ddMul_compSmart_exact, h]; simp

theorem theorem_symDag_sound (d : SymDag) :
    d.evalDag.toPA = d.toPA ∧
    (∀ x : DyadPos, evalSegSLP d.evalDag x = d.toPA.evalPt x) := by
  have hpa : d.evalDag.toPA = d.toPA := by
    induction d with
    | id => rfl
    | xGen => rfl
    | xInv => rfl
    | atom G => rfl
    | inv d ih =>
      simp only [SymDag.evalDag, SymDag.toPA, SymDag.toQuotDeriv, QuotDeriv.eval]
      rw [(theorem_segSlp_inv_sound d.evalDag).1, ih]; rfl
    | lift d ih =>
      simp only [SymDag.evalDag, SymDag.toPA, SymDag.toQuotDeriv, QuotDeriv.eval]
      rw [(theorem_segSlp_lift_sound d.evalDag).1, ih]; rfl
    | compSym d1 d2 ih1 ih2 =>
      simp only [SymDag.evalDag, SymDag.toPA, SymDag.toQuotDeriv, QuotDeriv.eval]
      rw [(theorem_compSegSLP_sym_auto_sound d2.evalDag d1.evalDag).1, ih1, ih2]; rfl
  exact ⟨hpa, fun x => by rw [theorem_evalSegSLP_sound, hpa]⟩

/-- Automatic `maxReps` bound eliminating external `maxR` assumptions:
    every base-atom `SymDag` satisfies `d.evalDag.maxReps ≤ 2 ^ d.height` and
    `log2Nat (d.evalDag.maxReps + 1) ≤ d.height + 1`! -/
theorem theorem_symDag_maxReps_le_pow2_height (d : SymDag) (hb : d.allBaseAtoms) :
    d.evalDag.maxReps ≤ 2 ^ d.height ∧
    log2Nat (d.evalDag.maxReps + 1) ≤ d.height + 1 := by
  have hpow : d.evalDag.maxReps ≤ 2 ^ d.height := by
    induction d with
    | id => simp [SymDag.evalDag, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height, SegSLP.id_maxReps]
    | xGen => simp [SymDag.evalDag, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height, SegSLP.xGen_maxReps]
    | xInv => simp [SymDag.evalDag, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height, SegSLP.xInv_maxReps]
    | atom _ => exact False.elim hb
    | inv d ih =>
      have h1 := ih hb
      dsimp only [SymDag.height] at h1
      simp only [SymDag.evalDag, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]
      rw [(theorem_segSlp_inv_sound d.evalDag).2.2, Nat.pow_succ]
      omega
    | lift d ih =>
      have h1 := ih hb
      dsimp only [SymDag.height] at h1
      simp only [SymDag.evalDag, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]
      rw [(theorem_segSlp_lift_sound d.evalDag).2.2, Nat.pow_succ]
      omega
    | compSym d1 d2 ih1 ih2 =>
      have h1 := ih1 hb.1
      have h2 := ih2 hb.2
      simp only [SymDag.evalDag, SymDag.height, SymDag.toQuotDeriv, QuotDeriv.height]
      have hauto := compSegSLP_sym_auto_maxReps d2.evalDag d1.evalDag
      have hm1 : 2 ^ d1.height ≤ 2 ^ max d1.height d2.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : 2 ^ d2.height ≤ 2 ^ max d1.height d2.height :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hmax : max d2.evalDag.maxReps d1.evalDag.maxReps ≤ 2 ^ max d1.height d2.height :=
        Nat.max_le.mpr ⟨Nat.le_trans h2 hm2, Nat.le_trans h1 hm1⟩
      rw [Nat.pow_succ, Nat.mul_comm _ 2]
      exact Nat.le_trans hauto (Nat.mul_le_mul_left 2 hmax)
  refine ⟨hpow, ?_⟩
  exact Nat.le_trans (log2Nat_mono (Nat.add_le_add_right hpow 1)) (log2Nat_pow2_succ_le d.height)

/-- Incremental online compiled wire storing BOTH `SymDag` and its cached compiled `SegSLP`
    (updated in ONE `compSegSLP_sym_auto` call per composition without re-traversing `dag`). -/
structure CompiledWire where
  dag  : SymDag
  slp  : SegSLP
  hslp : slp = dag.evalDag

def CompiledWire.id : CompiledWire := ⟨.id, SegSLP.id, rfl⟩
def CompiledWire.xGen : CompiledWire := ⟨.xGen, SegSLP.xGen, rfl⟩
def CompiledWire.xInv : CompiledWire := ⟨.xInv, SegSLP.xInv, rfl⟩

def CompiledWire.inv (w : CompiledWire) : CompiledWire :=
  match w with
  | ⟨.id, _, _⟩ => CompiledWire.id
  | ⟨d, s, hs⟩ =>
    match d, hs with
    | .id, _ => CompiledWire.id
    | .xGen, h => ⟨.inv .xGen, s.inv, by rw [h]; rfl⟩
    | .xInv, h => ⟨.inv .xInv, s.inv, by rw [h]; rfl⟩
    | .atom G, h => ⟨.inv (.atom G), s.inv, by rw [h]; rfl⟩
    | .inv d', h => ⟨.inv (.inv d'), s.inv, by rw [h]; rfl⟩
    | .lift d', h => ⟨.inv (.lift d'), s.inv, by rw [h]; rfl⟩
    | .compSym a b, h => ⟨.inv (.compSym a b), s.inv, by rw [h]; rfl⟩

def CompiledWire.lift (w : CompiledWire) : CompiledWire :=
  match w with
  | ⟨.id, _, _⟩ => CompiledWire.id
  | ⟨d, s, hs⟩ =>
    match d, hs with
    | .id, _ => CompiledWire.id
    | .xGen, h => ⟨.lift .xGen, s.lift, by rw [h]; rfl⟩
    | .xInv, h => ⟨.lift .xInv, s.lift, by rw [h]; rfl⟩
    | .atom G, h => ⟨.lift (.atom G), s.lift, by rw [h]; rfl⟩
    | .inv d', h => ⟨.lift (.inv d'), s.lift, by rw [h]; rfl⟩
    | .lift d', h => ⟨.lift (.lift d'), s.lift, by rw [h]; rfl⟩
    | .compSym a b, h => ⟨.lift (.compSym a b), s.lift, by rw [h]; rfl⟩

def CompiledWire.comp (w1 w2 : CompiledWire) : CompiledWire :=
  match w1, w2 with
  | ⟨d1, s1, h1⟩, ⟨d2, s2, h2⟩ =>
    if d1.isId then ⟨d2, s2, h2⟩
    else if d2.isId then ⟨d1, s1, h1⟩
    else ⟨.compSym d1 d2, compSegSLP_sym_auto s2 s1, by simp only [SymDag.evalDag, h1, h2]⟩

theorem CompiledWire.inv_dag (w : CompiledWire) : w.inv.dag = w.dag.invSmart := by
  rcases w with ⟨d, s, h⟩; cases d <;> rfl

theorem CompiledWire.lift_dag (w : CompiledWire) : w.lift.dag = w.dag.liftSmart := by
  rcases w with ⟨d, s, h⟩; cases d <;> rfl

theorem CompiledWire.comp_dag (w1 w2 : CompiledWire) : (w1.comp w2).dag = SymDag.compSmart w1.dag w2.dag := by
  rcases w1 with ⟨d1, s1, h1⟩; rcases w2 with ⟨d2, s2, h2⟩
  cases d1 <;> cases d2 <;> rfl

/-! ============================================================================
    PART 5: Concrete Operational 10-Tag `LS10` / `S8S10` Interaction-Net Compiler,
            Exact Active-Pair Bisimulation, Rule-by-Rule `ddMul` Accounting, &
            Zero-`Classical.choice` End-to-End Operational `DetPolyRAM(n + u)` Capstone
    ============================================================================ -/

-- =============================================================================
-- 5A. Parametric Full 10-Tag `LS10` Interaction-Net Semantics (All 25 Active Pairs!)
-- =============================================================================

inductive UTTerm where
  | var (i : Nat)
  | lam (body : UTTerm)
  | app (f a : UTTerm)
  deriving DecidableEq, Repr

def UTTerm.isClosedAt (depth : Nat) : UTTerm → Bool
  | .var i => Nat.blt i depth
  | .lam b => b.isClosedAt (depth + 1)
  | .app f a => f.isClosedAt depth && a.isClosedAt depth

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

def UTTerm.astSize : UTTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

/-- All 10 agent tags of `LS10FusedNet`:
    Positive: `L` (lam), `LA` (lapp), `P` (dupPos), `NP` (nfrcPos), `ep` (eraPos).
    Negative: `A` (app), `FR` (frc), `N` (dupNeg), `NN` (nfrcNeg), `en` (eraNeg). -/
inductive LS10Tag where
  | L | LA | P | NP | ep
  | A | FR | N | NN | en
  deriving DecidableEq, Repr

def isPosTag : LS10Tag → Bool
  | .L | .LA | .P | .NP | .ep => true
  | .A | .FR | .N | .NN | .en => false

def auxPols : LS10Tag → List Bool
  | .L  => [true, false]
  | .A  => [false, true]
  | .LA => [false, false]
  | .FR => [true]
  | .NN => [true]
  | .NP => [false]
  | .P  => [false, false]
  | .N  => [true, true]
  | .ep | .en => []

inductive LS10PortKind where
  | root
  | nd (i : Nat)
  | sk (i : Nat)
  deriving DecidableEq, Repr

abbrev LS10Port := LS10PortKind × Nat
abbrev LS10Arc (W : Type) := LS10Port × LS10Port × W

def isSkPort (p : LS10Port) : Bool :=
  match p.1 with | .sk _ => true | _ => false

structure LS10Node (W : Type) where
  id   : Nat
  tag  : LS10Tag
  wire : W
  deriving DecidableEq, Repr

structure LS10Net (W : Type) where
  nid   : Nat
  nodes : List (LS10Node W)
  mates : List (LS10Arc W)
  todo  : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Exact classification of ALL 14 operational rule branches covering all 25 tag pairs. -/
inductive LS10RuleClass where
  | era
  | lappPush
  | lamFrc
  | nfrcAnn
  | lamNfrc
  | nfrcPush
  | dupDemand
  | betaGt
  | betaLe
  | dupAnn
  | dupComm
  | dupApp
  | dupLam
  | dupLApp
  deriving DecidableEq, Repr

/-- Exact per-step operational decision witness (records active pair, rule fired, and
    the exact `Beta` / `ANN`/`COMM` dyadic evaluation outputs!). -/
structure LS10Decision where
  ruleClass : LS10RuleClass
  posId     : Nat
  negId     : Nat
  evalPtA   : Option DyadPos
  evalPtB   : Option DyadPos
  deriving DecidableEq, Repr

/-- Parametric wire algebra supporting both Pure-`F+` `PAHomeo` reference semantics and
    executable `SymDag` / `SegSLP` / `CompiledWire` operational compilers. -/
structure WireOps (W : Type) where
  wId     : W
  wXGen   : W
  wXInv   : W
  wInv    : W → W
  wLift   : W → W
  wComp   : W → W → W
  wEvalPt : W → DyadPos → DyadPos

/-- Exact wire-algebra homomorphism preserving all constructors AND point evaluation. -/
structure WireHom {W1 W2 : Type} (ops1 : WireOps W1) (ops2 : WireOps W2) (φ : W1 → W2) : Prop where
  map_id     : φ ops1.wId = ops2.wId
  map_xGen   : φ ops1.wXGen = ops2.wXGen
  map_xInv   : φ ops1.wXInv = ops2.wXInv
  map_inv    : ∀ w, φ (ops1.wInv w) = ops2.wInv (φ w)
  map_lift   : ∀ w, φ (ops1.wLift w) = ops2.wLift (φ w)
  map_comp   : ∀ w1 w2, φ (ops1.wComp w1 w2) = ops2.wComp (φ w1) (φ w2)
  map_evalPt : ∀ w x, ops1.wEvalPt w x = ops2.wEvalPt (φ w) x

def LS10Node.mapW {W1 W2 : Type} (φ : W1 → W2) (nd : LS10Node W1) : LS10Node W2 :=
  ⟨nd.id, nd.tag, φ nd.wire⟩

def LS10Arc.mapW {W1 W2 : Type} (φ : W1 → W2) (e : LS10Arc W1) : LS10Arc W2 :=
  (e.1, e.2.1, φ e.2.2)

def LS10Net.mapW {W1 W2 : Type} (φ : W1 → W2) (net : LS10Net W1) : LS10Net W2 :=
  ⟨net.nid, net.nodes.map (LS10Node.mapW φ), net.mates.map (LS10Arc.mapW φ), net.todo⟩

def ls10LookupNode {W : Type} : List (LS10Node W) → Nat → Option (LS10Node W)
  | [], _ => none
  | nd :: rest, i => if nd.id == i then some nd else ls10LookupNode rest i

def ls10LookupMate {W : Type} : List (LS10Arc W) → LS10Port → Option (LS10Port × W)
  | [], _ => none
  | (a, b, w) :: rest, p => if a == p then some (b, w) else ls10LookupMate rest p

def wireShift {W : Type} (ops : WireOps W) : Nat → W
  | 0 => ops.wId
  | k + 1 => ops.wComp (wireShift ops k) ops.wXInv

def ls10CompileRawGo {W : Type} (ops : WireOps W) :
    UTTerm → Nat → Nat → List (LS10Node W) → List (LS10Arc W) →
    LS10Port × List (Nat × LS10Port × Nat) × Nat × Nat × List (LS10Node W) × List (LS10Arc W)
  | .var i, nid, fresh, nodes, arcs =>
    let p : LS10Port := (.sk fresh, 0)
    (p, [(i, p, 0)], nid, fresh + 1, nodes, arcs)
  | .lam b, nid, fresh, nodes, arcs =>
    let (bp, vs, nid1, fresh1, nodes1, arcs1) := ls10CompileRawGo ops b nid fresh nodes arcs
    let li := nid1
    let nodes2 := ⟨li, .L, ops.wId⟩ :: nodes1
    let arcs2 := ((.nd li, 2), bp, ops.wId) :: arcs1
    let vs2 := (vs.filter (fun e => e.1 != 0)).map (fun (j, p, h) => (j - 1, p, h + 1))
    match vs.find? (fun e => e.1 == 0) with
    | some (_, vp, k) =>
      let arcs3 := ((.nd li, 1), vp, wireShift ops k) :: arcs2
      ((.nd li, 0), vs2, nid1 + 1, fresh1, nodes2, arcs3)
    | none =>
      let ei := nid1 + 1
      let nodes3 := ⟨ei, .en, ops.wId⟩ :: nodes2
      let arcs3 := ((.nd li, 1), (.nd ei, 0), ops.wId) :: arcs2
      ((.nd li, 0), vs2, nid1 + 2, fresh1, nodes3, arcs3)
  | .app f a, nid, fresh, nodes, arcs =>
    let (fp, vf, nid1, fresh1, nodes1, arcs1) := ls10CompileRawGo ops f nid fresh nodes arcs
    let (ap, va, nid2, fresh2, nodes2, arcs2) := ls10CompileRawGo ops a nid1 fresh1 nodes1 arcs1
    let ai := nid2
    let nodes3 := ⟨ai, .A, ops.wId⟩ :: nodes2
    let arcs3 := ((.nd ai, 0), fp, ops.wId) :: ((.nd ai, 1), ap, ops.wId) :: arcs2
    let vfOnly := vf.filter (fun e => !(va.any (fun ea => ea.1 == e.1)))
    let (vsFin, nidC, nodesC, arcsC) :=
      va.foldl
        (fun (acc : List (Nat × LS10Port × Nat) × Nat × List (LS10Node W) × List (LS10Arc W))
             (e : Nat × LS10Port × Nat) =>
          let (vsAcc, nidCur, nodesCur, arcsCur) := acc
          let (j, p, k) := e
          match vf.find? (fun ef => ef.1 == j) with
          | some (_, q, h) =>
            let di := nidCur
            let nodesCur' := ⟨di, .N, wireShift ops j⟩ :: nodesCur
            let arcsCur' := ((.nd di, 1), q, wireShift ops h) :: ((.nd di, 2), p, wireShift ops k) :: arcsCur
            ((j, (.nd di, 0), 0) :: vsAcc, nidCur + 1, nodesCur', arcsCur')
          | none =>
            ((j, p, k) :: vsAcc, nidCur, nodesCur, arcsCur))
        (vfOnly, nid2 + 1, nodes3, arcs3)
    ((.nd ai, 2), vsFin, nidC, fresh2, nodesC, arcsC)

def ls10BuildAdj {W : Type} (ops : WireOps W) (arcs : List (LS10Arc W)) : List (LS10Arc W) :=
  arcs.foldl (fun adj (a, b, w) => (a, b, w) :: (b, a, ops.wInv w) :: adj) []

def ls10LinkPorts {W : Type} (ops : WireOps W) (net : LS10Net W) (a b : LS10Port) (w : W) : LS10Net W :=
  if a == b then net
  else
    let mates' := (a, b, w) :: (b, a, ops.wInv w) :: net.mates
    let todo' :=
      match a, b with
      | (.nd i, 0), (.nd j, 0) =>
        match ls10LookupNode net.nodes i with
        | some ni => net.todo ++ [if isPosTag ni.tag then (i, j) else (j, i)]
        | none => net.todo
      | _, _ => net.todo
    { net with mates := mates', todo := todo' }

def ls10SpliceWalk {W : Type} (ops : WireOps W) :
    Nat → List (LS10Arc W) → LS10Port → LS10Port → W → LS10Port × W
  | 0, _, _, cur, w => (cur, w)
  | fuel + 1, adj, prev, cur, w =>
    if !isSkPort cur then (cur, w)
    else
      match adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none => (cur, w)
      | some (_, dst, v) =>
        ls10SpliceWalk ops fuel adj cur dst (ops.wComp w v)

def ls10SpliceStep {W : Type} (ops : WireOps W) (adj : List (LS10Arc W)) (net : LS10Net W) (st : LS10Arc W) : LS10Net W :=
  let (a, cur0, w0) := st
  match ls10LookupMate net.mates a with
  | some _ => net
  | none =>
    let (curF, wF) := ls10SpliceWalk ops (adj.length + 1) adj a cur0 w0
    ls10LinkPorts ops net a curF wF

def ls10SpliceArcs {W : Type} (ops : WireOps W) (net : LS10Net W) (arcs : List (LS10Arc W)) (compileMode : Bool) : LS10Net W :=
  let (direct, sockArcs) :=
    if compileMode then ([], arcs)
    else (arcs.filter (fun e => !isSkPort e.1 && !isSkPort e.2.1),
          arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1))
  let cur := direct.foldl (fun n (a, b, w) => ls10LinkPorts ops n a b w) net
  let adj := ls10BuildAdj ops sockArcs
  let starts := adj.filter (fun e => !isSkPort e.1)
  starts.foldl (ls10SpliceStep ops adj) cur

def ls10CompileNet {W : Type} (ops : WireOps W) (t : UTTerm) (withNfrc : Bool := false) : LS10Net W :=
  let (rp, _, nid, _, nodes, arcs) := ls10CompileRawGo ops t 0 0 [] []
  if withNfrc then
    let rn := nid
    let nodes' := ⟨rn, .NN, ops.wId⟩ :: nodes
    let arcs' := ((.root, 0), (.nd rn, 1), ops.wId) :: ((.nd rn, 0), rp, ops.wId) :: arcs
    ls10SpliceArcs ops ⟨nid + 1, nodes', [], []⟩ arcs' true
  else
    let arcs' := ((.root, 0), rp, ops.wId) :: arcs
    ls10SpliceArcs ops ⟨nid, nodes, [], []⟩ arcs' true

def ls10LiftAuxOne {W : Type} (i j x k : Nat) (mates arcs : List (LS10Arc W)) : List (LS10Arc W) × List (LS10Arc W) :=
  let pk : LS10Port := (.nd x, k)
  match ls10LookupMate mates pk with
  | none => (mates, arcs)
  | some (yh, v) =>
    let mates' := mates.filter (fun e => e.1 != pk && e.1 != yh)
    let dst : LS10Port :=
      match yh with
      | (.nd yid, yslot) => if yid == i || yid == j then (.sk yid, yslot) else yh
      | _ => yh
    (mates', ((.sk x, k), dst, v) :: arcs)

def ls10LiftAux {W : Type} (i j x : Nat) (tag : LS10Tag) (mates arcs : List (LS10Arc W)) : List (LS10Arc W) × List (LS10Arc W) :=
  match auxPols tag with
  | [] => (mates, arcs)
  | [_] => ls10LiftAuxOne i j x 1 mates arcs
  | _ :: _ :: _ =>
    let (m1, a1) := ls10LiftAuxOne i j x 1 mates arcs
    ls10LiftAuxOne i j x 2 m1 a1

/-- Complete 10-tag, 25-pair operational `LS10` active-pair contraction with exact `LS10Decision`. -/
def ls10FirePair {W : Type} (ops : WireOps W) (net : LS10Net W) (i j : Nat) (todoRest : List (Nat × Nat)) :
    Option (LS10Net W × LS10Decision) :=
  match ls10LookupNode net.nodes i, ls10LookupNode net.nodes j, ls10LookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some (_, w) =>
    let a := ni.tag; let wa := ni.wire
    let b := nj.tag; let wb := nj.wire
    let nodes0 := net.nodes.filter (fun nd => nd.id != i && nd.id != j)
    let mates0 := net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))
    let (mates1, arcs1) := ls10LiftAux i j i a mates0 []
    let (mates2, arcs) := ls10LiftAux i j j b mates1 arcs1
    let l1 : LS10Port := (.sk i, 1); let l2 : LS10Port := (.sk i, 2)
    let r1 : LS10Port := (.sk j, 1); let r2 : LS10Port := (.sk j, 2)
    let base : LS10Net W := ⟨net.nid, nodes0, mates2, todoRest⟩
    -- 1. Era (9 pairs: `ep >< *` or `* >< en`)
    if a == .ep || b == .en then
      let ends := if a == .ep then [r1, r2] else [l1, l2]
      let pols := if a == .ep then auxPols b else auxPols a
      let (niC, nds, acs) :=
        (List.zip ends pols).foldl
          (fun (acc : Nat × List (LS10Node W) × List (LS10Arc W)) (epPair : LS10Port × Bool) =>
            let (nc, ns, as0) := acc
            let (endP, pol) := epPair
            let tg : LS10Tag := if pol then .ep else .en
            (nc + 1, ⟨nc, tg, ops.wId⟩ :: ns, (endP, (.nd nc, 0), ops.wId) :: as0))
          (base.nid, base.nodes, arcs)
      some (ls10SpliceArcs ops { base with nid := niC, nodes := nds } acs false,
            ⟨.era, i, j, none, none⟩)
    -- 2. LAppPush (3 pairs: `LA >< {A, FR, NN}`)
    else if a == .LA && (b == .A || b == .FR || b == .NN) then
      let an := base.nid; let cn := base.nid + 1
      let nds := ⟨cn, b, ops.wId⟩ :: ⟨an, .A, ops.wId⟩ :: base.nodes
      let bAux := match auxPols b with
        | [] => []
        | [_] => [(r1, (.nd cn, 1), ops.wId)]
        | _ :: _ :: _ => [(r1, (.nd cn, 1), ops.wId), (r2, (.nd cn, 2), ops.wId)]
      let acs := [(l1, (.nd an, 1), ops.wId), (l2, (.nd an, 0), ops.wId),
                  ((.nd an, 2), (.nd cn, 0), w)] ++ bAux ++ arcs
      some (ls10SpliceArcs ops { base with nid := base.nid + 2, nodes := nds } acs false,
            ⟨.lappPush, i, j, none, none⟩)
    -- 3. LamFrc (`L >< FR`)
    else if a == .L && b == .FR then
      let ln := base.nid
      let nds := ⟨ln, .L, ops.wId⟩ :: base.nodes
      let acs := [((.nd ln, 0), r1, w), (l1, (.nd ln, 1), ops.wId), (l2, (.nd ln, 2), ops.wId)] ++ arcs
      some (ls10SpliceArcs ops { base with nid := base.nid + 1, nodes := nds } acs false,
            ⟨.lamFrc, i, j, none, none⟩)
    -- 4. NfrcAnn (`NP >< NN`)
    else if a == .NP && b == .NN then
      some (ls10SpliceArcs ops base ((l1, r1, w) :: arcs) false,
            ⟨.nfrcAnn, i, j, none, none⟩)
    -- 5. LamNfrc (`L >< NN`)
    else if a == .L && b == .NN then
      let c0 := base.nid
      let nds := ⟨c0+2, .NN, ops.wId⟩ :: ⟨c0+1, .NP, ops.wId⟩ :: ⟨c0, .L, ops.wId⟩ :: base.nodes
      let acs := [((.nd c0, 0), r1, w), (l1, (.nd (c0+1), 0), ops.wId), (l2, (.nd (c0+2), 0), ops.wId),
                  ((.nd (c0+1), 1), (.nd c0, 1), ops.wId), ((.nd (c0+2), 1), (.nd c0, 2), ops.wId)] ++ arcs
      some (ls10SpliceArcs ops { base with nid := c0 + 3, nodes := nds } acs false,
            ⟨.lamNfrc, i, j, none, none⟩)
    -- 6. NfrcPush (3 pairs: `NP >< {A, FR, N}`)
    else if a == .NP && (b == .A || b == .FR || b == .N) then
      let c0 := base.nid
      let nd0 : LS10Node W := ⟨c0, b, if b == .N then wb else ops.wId⟩
      let ends := [r1, r2]
      let pols := auxPols b
      let (niC, nds, acs) :=
        (List.zip (List.zip ends [1, 2]) pols).foldl
          (fun (acc : Nat × List (LS10Node W) × List (LS10Arc W)) (item : (LS10Port × Nat) × Bool) =>
            let (nc, ns, as0) := acc
            let ((endP, slot), pol) := item
            let tg : LS10Tag := if pol then .NP else .NN
            (nc + 1, ⟨nc, tg, ops.wId⟩ :: ns,
             ((.nd nc, 0), endP, ops.wId) :: ((.nd c0, slot), (.nd nc, 1), ops.wId) :: as0))
          (c0 + 1, nd0 :: base.nodes, (l1, (.nd c0, 0), w) :: arcs)
      some (ls10SpliceArcs ops { base with nid := niC, nodes := nds } acs false,
            ⟨.nfrcPush, i, j, none, none⟩)
    -- 7. DupDemand (2 pairs: `P >< {FR, NN}`)
    else if a == .P && (b == .FR || b == .NN) then
      let c0 := base.nid
      let nds := ⟨c0+2, .P, wa⟩ :: ⟨c0+1, b, ops.wId⟩ :: ⟨c0, b, ops.wId⟩ :: base.nodes
      let acs := [(l1, (.nd c0, 0), ops.wId), (l2, (.nd (c0+1), 0), ops.wId),
                  ((.nd (c0+2), 0), r1, w),
                  ((.nd c0, 1), (.nd (c0+2), 1), ops.wId),
                  ((.nd (c0+1), 1), (.nd (c0+2), 2), ops.wId)] ++ arcs
      some (ls10SpliceArcs ops { base with nid := c0 + 3, nodes := nds } acs false,
            ⟨.dupDemand, i, j, none, none⟩)
    -- 8. Beta (`L >< A`) — exact `wEvalPt w 1` branch decision!
    else if a == .L && b == .A then
      let ptW := ops.wEvalPt w DyadPos.one
      match DyadPos.cmp ptW DyadPos.one with
      | .gt =>
        let v := ops.wComp (ops.wLift w) ops.wXGen
        some (ls10SpliceArcs ops base ((l1, r1, v) :: (l2, r2, v) :: arcs) false,
              ⟨.betaGt, i, j, some ptW, none⟩)
      | _ =>
        let v := ops.wComp ops.wXGen w
        some (ls10SpliceArcs ops base ((l1, r1, v) :: (l2, r2, v) :: arcs) false,
              ⟨.betaLe, i, j, some ptW, none⟩)
    -- 9. DupAnn / DupComm (`P >< N`) — exact active-pair `ANN`/`COMM` decision!
    else if a == .P && b == .N then
      let ptA := ops.wEvalPt w (ops.wEvalPt wa DyadPos.one)
      let ptB := ops.wEvalPt wb DyadPos.one
      if ptA == ptB then
        some (ls10SpliceArcs ops base ((l1, r1, w) :: (l2, r2, w) :: arcs) false,
              ⟨.dupAnn, i, j, some ptA, some ptB⟩)
      else
        let u := ops.wComp wb (ops.wInv w)
        let v := ops.wComp wa w
        let c0 := base.nid
        let nds := ⟨c0+3, .P, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .N, u⟩ :: ⟨c0, .N, u⟩ :: base.nodes
        let acs :=
          [(l1, (.nd c0, 0), ops.wId), (l2, (.nd (c0+1), 0), ops.wId),
           ((.nd (c0+2), 0), r1, ops.wId), ((.nd (c0+3), 0), r2, ops.wId),
           ((.nd c0, 1), (.nd (c0+2), 1), w), ((.nd c0, 2), (.nd (c0+3), 1), w),
           ((.nd (c0+1), 1), (.nd (c0+2), 2), w), ((.nd (c0+1), 2), (.nd (c0+3), 2), w)] ++ arcs
        some (ls10SpliceArcs ops { base with nid := c0 + 4, nodes := nds } acs false,
              ⟨.dupComm, i, j, some ptA, some ptB⟩)
    -- 10. DupApp (`P >< A`)
    else if a == .P && b == .A then
      let v := ops.wComp wa w
      let c0 := base.nid
      let nds := ⟨c0+3, .P, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .A, ops.wId⟩ :: ⟨c0, .A, ops.wId⟩ :: base.nodes
      let acs :=
        [(l1, (.nd c0, 0), w), (l2, (.nd (c0+1), 0), w),
         ((.nd (c0+2), 0), r1, ops.wId), ((.nd (c0+3), 0), r2, ops.wId),
         ((.nd c0, 1), (.nd (c0+2), 1), ops.wId), ((.nd c0, 2), (.nd (c0+3), 1), ops.wId),
         ((.nd (c0+1), 1), (.nd (c0+2), 2), ops.wId), ((.nd (c0+1), 2), (.nd (c0+3), 2), ops.wId)] ++ arcs
      some (ls10SpliceArcs ops { base with nid := c0 + 4, nodes := nds } acs false,
            ⟨.dupApp, i, j, none, none⟩)
    -- 11. DupLam (`L >< N`)
    else if a == .L && b == .N then
      let v := ops.wComp ops.wXInv (ops.wLift (ops.wComp wb (ops.wInv w)))
      let c0 := base.nid
      let nds := ⟨c0+3, .N, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .L, ops.wId⟩ :: ⟨c0, .L, ops.wId⟩ :: base.nodes
      let acs :=
        [((.nd c0, 0), r1, w), ((.nd (c0+1), 0), r2, w),
         (l1, (.nd (c0+2), 0), ops.wId), (l2, (.nd (c0+3), 0), ops.wId),
         ((.nd (c0+2), 1), (.nd c0, 1), ops.wId), ((.nd (c0+2), 2), (.nd (c0+1), 1), ops.wId),
         ((.nd (c0+3), 1), (.nd c0, 2), ops.wId), ((.nd (c0+3), 2), (.nd (c0+1), 2), ops.wId)] ++ arcs
      some (ls10SpliceArcs ops { base with nid := c0 + 4, nodes := nds } acs false,
            ⟨.dupLam, i, j, none, none⟩)
    -- 12. DupLApp (`LA >< N`)
    else if a == .LA && b == .N then
      let v := ops.wComp wb (ops.wInv w)
      let c0 := base.nid
      let nds := ⟨c0+3, .N, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .LA, ops.wId⟩ :: ⟨c0, .LA, ops.wId⟩ :: base.nodes
      let acs :=
        [((.nd c0, 0), r1, w), ((.nd (c0+1), 0), r2, w),
         (l1, (.nd (c0+2), 0), ops.wId), (l2, (.nd (c0+3), 0), ops.wId),
         ((.nd (c0+2), 1), (.nd c0, 1), ops.wId), ((.nd (c0+2), 2), (.nd (c0+1), 1), ops.wId),
         ((.nd (c0+3), 1), (.nd c0, 2), ops.wId), ((.nd (c0+3), 2), (.nd (c0+1), 2), ops.wId)] ++ arcs
      some (ls10SpliceArcs ops { base with nid := c0 + 4, nodes := nds } acs false,
            ⟨.dupLApp, i, j, none, none⟩)
    else none
  | _, _, _ => none

def ls10Step {W : Type} (ops : WireOps W) (net : LS10Net W) : Option (LS10Net W × LS10Decision) :=
  match net.todo with
  | [] => none
  | (i, j) :: rest => ls10FirePair ops net i j rest

def ls10Run {W : Type} (ops : WireOps W) : Nat → LS10Net W → Option (LS10Net W × List LS10Decision)
  | 0, net => some (net, [])
  | k + 1, net =>
    match ls10Step ops net with
    | none => none
    | some (net', dec) =>
      match ls10Run ops k net' with
      | none => none
      | some (netFin, decs) => some (netFin, dec :: decs)

-- Concrete WireOps instances:
/-- Pure-`F+` `PAHomeo` reference semantics. -/
def paWireOps : WireOps PAHomeo where
  wId     := PAHomeo.id
  wXGen   := PAHomeo.xGen
  wXInv   := PAHomeo.xInv
  wInv    := PAHomeo.inv
  wLift   := PAHomeo.lift
  wComp   := PAHomeo.comp
  wEvalPt := PAHomeo.evalPt

/-- Executable `SymDag` (`SegSLP` + `.affineRepeat`) compiler evaluating every active pair via `evalSegSLP`! -/
def symDagWireOps : WireOps SymDag where
  wId     := .id
  wXGen   := .xGen
  wXInv   := .xInv
  wInv    := SymDag.invSmart
  wLift   := SymDag.liftSmart
  wComp   := SymDag.compSmart
  wEvalPt := fun d x => evalSegSLP d.evalDag x

/-- Online incremental `CompiledWire` compiler maintaining a cached `SegSLP` at every step! -/
def compiledWireOps : WireOps CompiledWire where
  wId     := CompiledWire.id
  wXGen   := CompiledWire.xGen
  wXInv   := CompiledWire.xInv
  wInv    := CompiledWire.inv
  wLift   := CompiledWire.lift
  wComp   := CompiledWire.comp
  wEvalPt := fun w x => evalSegSLP w.slp x

/-- Constructive `SymDag` compiler parameterized by any `SegSLP` realization oracle
    (uses `evalSegSLP` directly on every step with ZERO `Classical.choice`!). -/
def realizedSymWireOps (realize : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f }) : WireOps SymDag where
  wId     := .id
  wXGen   := .xGen
  wXInv   := .xInv
  wInv    := SymDag.invSmart
  wLift   := SymDag.liftSmart
  wComp   := SymDag.compSmart
  wEvalPt := fun d x => evalSegSLP (realize d.toPA).val x

-- =============================================================================
-- 5A+. Generic Zero-`Classical.choice` Operational Bisimulation & `SymDag` Instantiation
-- =============================================================================

theorem ls10LookupNode_mapW {W1 W2 : Type} (φ : W1 → W2) (nodes : List (LS10Node W1)) (i : Nat) :
    ls10LookupNode (nodes.map (LS10Node.mapW φ)) i = (ls10LookupNode nodes i).map (LS10Node.mapW φ) := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    unfold ls10LookupNode; simp only [List.map_cons, LS10Node.mapW]
    by_cases h : (nd.id == i) = true
    · simp [h, LS10Node.mapW]
    · have hf : (nd.id == i) = false := Bool.eq_false_iff.mpr h
      simp [hf, ih]

theorem ls10LookupMate_mapW {W1 W2 : Type} (φ : W1 → W2) (mates : List (LS10Arc W1)) (p : LS10Port) :
    ls10LookupMate (mates.map (LS10Arc.mapW φ)) p =
    (ls10LookupMate mates p).map (fun (q, w) => (q, φ w)) := by
  induction mates with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a, b, w⟩
    unfold ls10LookupMate; simp only [List.map_cons, LS10Arc.mapW]
    by_cases h : (a == p) = true
    · simp [h]
    · have hf : (a == p) = false := Bool.eq_false_iff.mpr h
      simp [hf, ih]

theorem wireShift_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (k : Nat) :
    φ (wireShift ops1 k) = wireShift ops2 k := by
  induction k with
  | zero => exact H.map_id
  | succ k ih =>
    unfold wireShift; rw [H.map_comp, ih, H.map_xInv]

theorem ls10BuildAdj_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (arcs : List (LS10Arc W1)) :
    (ls10BuildAdj ops1 arcs).map (LS10Arc.mapW φ) = ls10BuildAdj ops2 (arcs.map (LS10Arc.mapW φ)) := by
  unfold ls10BuildAdj
  have hgen : ∀ (xs : List (LS10Arc W1)) (acc : List (LS10Arc W1)),
      (xs.foldl (fun adj (a, b, w) => (a, b, w) :: (b, a, ops1.wInv w) :: adj) acc).map (LS10Arc.mapW φ) =
      (xs.map (LS10Arc.mapW φ)).foldl (fun adj (a, b, w) => (a, b, w) :: (b, a, ops2.wInv w) :: adj)
        (acc.map (LS10Arc.mapW φ)) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro acc; rcases e with ⟨a, b, w⟩
      simp only [List.map_cons, List.foldl_cons, LS10Arc.mapW]
      rw [ih]; simp only [List.map_cons, LS10Arc.mapW, H.map_inv]
  exact hgen arcs []

theorem ls10LinkPorts_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (net : LS10Net W1) (a b : LS10Port) (w : W1) :
    (ls10LinkPorts ops1 net a b w).mapW φ = ls10LinkPorts ops2 (net.mapW φ) a b (φ w) := by
  unfold ls10LinkPorts
  by_cases hab : (a == b) = true
  · simp [hab]
  · have hbf : (a == b) = false := Bool.eq_false_iff.mpr hab
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, LS10Net.mapW, List.map_cons, LS10Arc.mapW, H.map_inv]
    congr 1
    cases a with | mk ak aslot =>
    cases b with | mk bk bslot =>
    cases ak with
    | root | sk _ => rfl
    | nd _ =>
      cases aslot with
      | succ _ => rfl
      | zero =>
        cases bk with
        | root | sk _ => rfl
        | nd _ =>
          cases bslot with
          | succ _ => rfl
          | zero =>
            dsimp only
            rw [ls10LookupNode_mapW]
            cases ls10LookupNode net.nodes _ with
            | none => rfl
            | some ni => rfl

theorem ls10SpliceWalk_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (fuel : Nat) (adj : List (LS10Arc W1)) (prev cur : LS10Port) (w : W1) :
    let res := ls10SpliceWalk ops1 fuel adj prev cur w
    (res.1, φ res.2) = ls10SpliceWalk ops2 fuel (adj.map (LS10Arc.mapW φ)) prev cur (φ w) := by
  induction fuel generalizing prev cur w with
  | zero => rfl
  | succ fuel ih =>
    unfold ls10SpliceWalk
    by_cases hsk : (!isSkPort cur) = true
    · simp [hsk]
    · have hskf : (!isSkPort cur) = false := Bool.eq_false_iff.mpr hsk
      simp only [hskf, Bool.false_eq_true, ↓reduceIte]
      have hfind : ∀ (xs : List (LS10Arc W1)),
          (xs.map (LS10Arc.mapW φ)).find? (fun e => e.1 == cur && e.2.1 != prev) =
          (xs.find? (fun e => e.1 == cur && e.2.1 != prev)).map (LS10Arc.mapW φ) := by
        intro xs; induction xs with
        | nil => rfl
        | cons e es ihe =>
          rcases e with ⟨u, v, ew⟩
          simp only [List.map_cons, List.find?, LS10Arc.mapW]
          by_cases hp : (u == cur && v != prev) = true
          · simp [hp, LS10Arc.mapW]
          · have hpf : (u == cur && v != prev) = false := Bool.eq_false_iff.mpr hp
            simp only [hpf]; exact ihe
      rw [hfind adj]
      cases adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none => rfl
      | some e =>
        rcases e with ⟨_, dst, v⟩
        simp only [Option.map_some, LS10Arc.mapW]
        rw [← H.map_comp]
        exact ih cur dst (ops1.wComp w v)

theorem ls10SpliceStep_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (adj : List (LS10Arc W1)) (net : LS10Net W1) (st : LS10Arc W1) :
    (ls10SpliceStep ops1 adj net st).mapW φ =
    ls10SpliceStep ops2 (adj.map (LS10Arc.mapW φ)) (net.mapW φ) (LS10Arc.mapW φ st) := by
  rcases st with ⟨a, cur0, w0⟩
  unfold ls10SpliceStep
  simp only [LS10Arc.mapW, LS10Net.mapW]
  rw [ls10LookupMate_mapW]
  cases ls10LookupMate net.mates a with
  | some _ => rfl
  | none =>
    simp only [Option.map_none, List.length_map]
    have hw := ls10SpliceWalk_mapW H (adj.length + 1) adj a cur0 w0
    dsimp only at hw
    generalize h1 : ls10SpliceWalk ops1 (adj.length + 1) adj a cur0 w0 = res1 at hw ⊢
    rcases res1 with ⟨curF, wF⟩
    rw [← hw]
    exact ls10LinkPorts_mapW H net a curF wF

theorem ls10SpliceArcs_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (net : LS10Net W1) (arcs : List (LS10Arc W1)) (cm : Bool) :
    (ls10SpliceArcs ops1 net arcs cm).mapW φ =
    ls10SpliceArcs ops2 (net.mapW φ) (arcs.map (LS10Arc.mapW φ)) cm := by
  have hfilt : ∀ (p : LS10Port → LS10Port → Bool) (xs : List (LS10Arc W1)),
      (xs.map (LS10Arc.mapW φ)).filter (fun e => p e.1 e.2.1) =
      (xs.filter (fun e => p e.1 e.2.1)).map (LS10Arc.mapW φ) := by
    intro p xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨u, v, w⟩; simp only [List.map_cons, List.filter_cons, LS10Arc.mapW]
      cases p u v <;> simp [ih, LS10Arc.mapW]
  have hfold_link : ∀ (xs : List (LS10Arc W1)) (n : LS10Net W1),
      (xs.foldl (fun n (a, b, w) => ls10LinkPorts ops1 n a b w) n).mapW φ =
      (xs.map (LS10Arc.mapW φ)).foldl (fun n (a, b, w) => ls10LinkPorts ops2 n a b w) (n.mapW φ) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro n; rcases x with ⟨a, b, w⟩
      simp only [List.map_cons, List.foldl_cons, LS10Arc.mapW]
      rw [ih, ls10LinkPorts_mapW H]
  have hfold_sp : ∀ (adj : List (LS10Arc W1)) (xs : List (LS10Arc W1)) (n : LS10Net W1),
      (xs.foldl (ls10SpliceStep ops1 adj) n).mapW φ =
      (xs.map (LS10Arc.mapW φ)).foldl (ls10SpliceStep ops2 (adj.map (LS10Arc.mapW φ))) (n.mapW φ) := by
    intro adj xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro n; simp only [List.map_cons, List.foldl_cons]
      rw [ih, ls10SpliceStep_mapW H]
  unfold ls10SpliceArcs
  cases cm with
  | true =>
    simp only [↓reduceIte, List.foldl_nil]
    rw [← ls10BuildAdj_mapW H, hfilt (fun a _ => !isSkPort a), hfold_sp]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfilt (fun a b => !isSkPort a && !isSkPort b), hfilt (fun a b => isSkPort a || isSkPort b)]
    rw [← ls10BuildAdj_mapW H, hfilt (fun a _ => !isSkPort a), hfold_sp, hfold_link]

theorem ls10CompileRawGo_mapW {W1 W2 : Type} {ops1 : WireOps W1} {ops2 : WireOps W2} {φ : W1 → W2}
    (H : WireHom ops1 ops2 φ) (t : UTTerm) :
    ∀ nid fresh nodes arcs,
      let r1 := ls10CompileRawGo ops1 t nid fresh nodes arcs
      let r2 := ls10CompileRawGo ops2 t nid fresh (nodes.map (LS10Node.mapW φ)) (arcs.map (LS10Arc.mapW φ))
      r2 = (r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1,
            r1.2.2.2.2.1.map (LS10Node.mapW φ), r1.2.2.2.2.2.map (LS10Arc.mapW φ)) := by
  induction t with
  | var i => intro _ _ _ _; rfl
  | lam b ih =>
    intro nid fresh nodes arcs
    dsimp only [ls10CompileRawGo]
    have hrec := ih nid fresh nodes arcs
    dsimp only at hrec
    rw [hrec]
    generalize ls10CompileRawGo ops1 b nid fresh nodes arcs = rb
    rcases rb with ⟨bp, vs, nid1, fresh1, nodes1, arcs1⟩
    dsimp only
    cases vs.find? (fun e => e.1 == 0) with
    | none => simp [LS10Node.mapW, LS10Arc.mapW, H.map_id]
    | some e =>
      rcases e with ⟨_, vp, k⟩
      simp [LS10Node.mapW, LS10Arc.mapW, H.map_id, wireShift_mapW H]
  | app f a ihf iha =>
    intro nid fresh nodes arcs
    dsimp only [ls10CompileRawGo]
    have hrf := ihf nid fresh nodes arcs
    dsimp only at hrf; rw [hrf]
    generalize ls10CompileRawGo ops1 f nid fresh nodes arcs = rf
    rcases rf with ⟨fp, vf, nid1, fresh1, nodes1, arcs1⟩
    dsimp only
    have hra := iha nid1 fresh1 nodes1 arcs1
    dsimp only at hra; rw [hra]
    generalize ls10CompileRawGo ops1 a nid1 fresh1 nodes1 arcs1 = ra
    rcases ra with ⟨ap, va, nid2, fresh2, nodes2, arcs2⟩
    dsimp only
    have hfold : ∀ (xs : List (Nat × LS10Port × Nat)) (vsAcc : List (Nat × LS10Port × Nat))
        (nidCur : Nat) (nodesCur : List (LS10Node W1)) (arcsCur : List (LS10Arc W1)),
        let rf1 := xs.foldl
          (fun acc e =>
            let (vsA, nc, ns, as0) := acc; let (j, p, k) := e
            match vf.find? (fun ef => ef.1 == j) with
            | some (_, q, h) =>
              ((j, (.nd nc, 0), 0) :: vsA, nc + 1, ⟨nc, .N, wireShift ops1 j⟩ :: ns,
               ((.nd nc, 1), q, wireShift ops1 h) :: ((.nd nc, 2), p, wireShift ops1 k) :: as0)
            | none => ((j, p, k) :: vsA, nc, ns, as0))
          (vsAcc, nidCur, nodesCur, arcsCur)
        xs.foldl
          (fun acc e =>
            let (vsA, nc, ns, as0) := acc; let (j, p, k) := e
            match vf.find? (fun ef => ef.1 == j) with
            | some (_, q, h) =>
              ((j, (.nd nc, 0), 0) :: vsA, nc + 1, ⟨nc, .N, wireShift ops2 j⟩ :: ns,
               ((.nd nc, 1), q, wireShift ops2 h) :: ((.nd nc, 2), p, wireShift ops2 k) :: as0)
            | none => ((j, p, k) :: vsA, nc, ns, as0))
          (vsAcc, nidCur, nodesCur.map (LS10Node.mapW φ), arcsCur.map (LS10Arc.mapW φ)) =
        (rf1.1, rf1.2.1, rf1.2.2.1.map (LS10Node.mapW φ), rf1.2.2.2.map (LS10Arc.mapW φ)) := by
      intro xs; induction xs with
      | nil => intro _ _ _ _; rfl
      | cons e es ihe =>
        intro vsAcc nidCur nodesCur arcsCur
        rcases e with ⟨j, p, k⟩
        simp only [List.foldl_cons]
        cases vf.find? (fun ef => ef.1 == j) with
        | none => exact ihe _ _ _ _
        | some ef =>
          rcases ef with ⟨_, q, h⟩
          have heq := ihe ((j, (.nd nidCur, 0), 0) :: vsAcc) (nidCur + 1)
            (⟨nidCur, .N, wireShift ops1 j⟩ :: nodesCur)
            (((.nd nidCur, 1), q, wireShift ops1 h) :: ((.nd nidCur, 2), p, wireShift ops1 k) :: arcsCur)
          simpa only [List.map_cons, LS10Node.mapW, LS10Arc.mapW, wireShift_mapW H] using heq
    have hf' := hfold va (vf.filter (fun e => !(va.any (fun ea => ea.1 == e.1)))) (nid2 + 1)
      (⟨nid2, .A, ops1.wId⟩ :: nodes2)
      (((.nd nid2, 0), fp, ops1.wId) :: ((.nd nid2, 1), ap, ops1.wId) :: arcs2)
    simp only [List.map_cons, LS10Node.mapW, LS10Arc.mapW, H.map_id] at hf'
    rw [hf']

theorem ls10LiftAuxOne_mapW {W1 W2 : Type} (φ : W1 → W2) (i j x k : Nat)
    (mates arcs : List (LS10Arc W1)) :
    let r1 := ls10LiftAuxOne i j x k mates arcs
    ls10LiftAuxOne i j x k (mates.map (LS10Arc.mapW φ)) (arcs.map (LS10Arc.mapW φ)) =
    (r1.1.map (LS10Arc.mapW φ), r1.2.map (LS10Arc.mapW φ)) := by
  dsimp only [ls10LiftAuxOne]
  rw [ls10LookupMate_mapW]
  cases ls10LookupMate mates (.nd x, k) with
  | none => rfl
  | some p =>
    rcases p with ⟨yh, v⟩
    simp only [Option.map_some, List.map_cons, LS10Arc.mapW]
    congr 1
    induction mates with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨a, b, w⟩
      simp only [List.map_cons, List.filter_cons, LS10Arc.mapW]
      cases (a != (.nd x, k) && a != yh) <;> simp [ih, LS10Arc.mapW]

theorem ls10LiftAux_mapW {W1 W2 : Type} (φ : W1 → W2) (i j x : Nat) (tag : LS10Tag)
    (mates arcs : List (LS10Arc W1)) :
    let r1 := ls10LiftAux i j x tag mates arcs
    ls10LiftAux i j x tag (mates.map (LS10Arc.mapW φ)) (arcs.map (LS10Arc.mapW φ)) =
    (r1.1.map (LS10Arc.mapW φ), r1.2.map (LS10Arc.mapW φ)) := by
  unfold ls10LiftAux
  cases auxPols tag with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => exact ls10LiftAuxOne_mapW φ i j x 1 mates arcs
    | cons _ _ =>
      dsimp only
      rw [ls10LiftAuxOne_mapW φ i j x 1 mates arcs]
      exact ls10LiftAuxOne_mapW φ i j x 2 _ _

private theorem filter_nodes_mapW {W1 W2 : Type} (φ : W1 → W2) (p : Nat → Bool) (ns : List (LS10Node W1)) :
    (ns.map (LS10Node.mapW φ)).filter (fun nd => p nd.id) =
    (ns.filter (fun nd => p nd.id)).map (LS10Node.mapW φ) := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, LS10Node.mapW]
    cases p x.id <;> simp [ih, LS10Node.mapW]

private theorem filter_mates_mapW {W1 W2 : Type} (φ : W1 → W2) (p : LS10Port → Bool) (ms : List (LS10Arc W1)) :
    (ms.map (LS10Arc.mapW φ)).filter (fun e => p e.1) =
    (ms.filter (fun e => p e.1)).map (LS10Arc.mapW φ) := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, b, w⟩
    simp only [List.map_cons, List.filter_cons, LS10Arc.mapW]
    cases p a <;> simp [ih, LS10Arc.mapW]

/-- Headline Theorem 1 (`theorem_ls10_wireHom_bisimulation`):
    100% Constructive Zero-`Classical.choice` (`[propext, Quot.sound]` only!) Operational Bisimulation
    for the full 10-tag, 25-pair `LS10` interaction net across ANY `WireHom ops1 ops2 φ`! -/
theorem theorem_ls10_wireHom_bisimulation
    {W1 W2 : Type} (ops1 : WireOps W1) (ops2 : WireOps W2) (φ : W1 → W2)
    (H : WireHom ops1 ops2 φ) :
    -- (1) Exact compilation bisimulation
    (∀ (t : UTTerm) (withNfrc : Bool),
      (ls10CompileNet ops1 t withNfrc).mapW φ = ls10CompileNet ops2 t withNfrc) ∧
    -- (2) Exact single-step & active-pair decision bisimulation (EVERY `ANN`/`COMM` & `Beta` decision identical!)
    (∀ (net : LS10Net W1),
      (ls10Step ops1 net).map (fun (n', d) => (n'.mapW φ, d)) = ls10Step ops2 (net.mapW φ)) ∧
    -- (3) Exact multi-step trace bisimulation for ALL `k : Nat`
    (∀ (k : Nat) (net : LS10Net W1),
      (ls10Run ops1 k net).map (fun (n', ds) => (n'.mapW φ, ds)) = ls10Run ops2 k (net.mapW φ)) := by
  have hcomp : ∀ (t : UTTerm) (withNfrc : Bool),
      (ls10CompileNet ops1 t withNfrc).mapW φ = ls10CompileNet ops2 t withNfrc := by
    intro t withNfrc; unfold ls10CompileNet
    have hr := ls10CompileRawGo_mapW H t 0 0 [] []
    dsimp only [List.map_nil] at hr
    rw [hr]
    generalize ls10CompileRawGo ops1 t 0 0 [] [] = r0
    rcases r0 with ⟨rp, _, nid, _, nodes, arcs⟩
    cases withNfrc with
    | true =>
      simp only [↓reduceIte]
      rw [ls10SpliceArcs_mapW H]
      simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ls10SpliceArcs_mapW H]
      simp [LS10Net.mapW, LS10Arc.mapW, H.map_id]
  have hfire : ∀ (net : LS10Net W1) (i j : Nat) (rest : List (Nat × Nat)),
      (ls10FirePair ops1 net i j rest).map (fun (n', d) => (n'.mapW φ, d)) =
      ls10FirePair ops2 (net.mapW φ) i j rest := by
    intro net i j rest
    unfold ls10FirePair
    have hnet_nodes : (net.mapW φ).nodes = net.nodes.map (LS10Node.mapW φ) := rfl
    have hnet_mates : (net.mapW φ).mates = net.mates.map (LS10Arc.mapW φ) := rfl
    have hnet_nid : (net.mapW φ).nid = net.nid := rfl
    rw [hnet_nodes, hnet_mates, hnet_nid, ls10LookupNode_mapW, ls10LookupNode_mapW, ls10LookupMate_mapW]
    cases hi : ls10LookupNode net.nodes i with
    | none => rfl
    | some ni =>
      cases hj : ls10LookupNode net.nodes j with
      | none => simp [Option.map]
      | some nj =>
        cases hm : ls10LookupMate net.mates (.nd i, 0) with
        | none => simp [Option.map]
        | some mw =>
          rcases mw with ⟨mp, w⟩
          simp only [Option.map_some, LS10Node.mapW]
          rw [filter_nodes_mapW φ (fun id => id != i && id != j) net.nodes]
          rw [filter_mates_mapW φ (fun p => p != (.nd i, 0) && p != (.nd j, 0)) net.mates]
          have hl1 := ls10LiftAux_mapW φ i j i ni.tag (net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))) []
          simp only [List.map_nil] at hl1
          rw [hl1]
          generalize ls10LiftAux i j i ni.tag (net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))) [] = p1
          rcases p1 with ⟨mates1, arcs1⟩
          have hl2 := ls10LiftAux_mapW φ i j j nj.tag mates1 arcs1
          dsimp only at hl2 ⊢
          rw [hl2]
          generalize ls10LiftAux i j j nj.tag mates1 arcs1 = p2
          rcases p2 with ⟨mates2, arcs⟩
          dsimp only
          -- Split cleanly over all 12 rule branches!
          by_cases h1 : (ni.tag == .ep || nj.tag == .en) = true
          · simp only [h1, ↓reduceIte]
            have hfold_era : ∀ (xs : List (LS10Port × Bool)) (nc : Nat) (ns : List (LS10Node W1)) (as0 : List (LS10Arc W1)),
                let r1 := xs.foldl (fun acc epPair =>
                  let (nc, ns, as0) := acc; let (endP, pol) := epPair
                  let tg : LS10Tag := if pol then .ep else .en
                  (nc + 1, ⟨nc, tg, ops1.wId⟩ :: ns, (endP, (.nd nc, 0), ops1.wId) :: as0)) (nc, ns, as0)
                xs.foldl (fun acc epPair =>
                  let (nc, ns, as0) := acc; let (endP, pol) := epPair
                  let tg : LS10Tag := if pol then .ep else .en
                  (nc + 1, ⟨nc, tg, ops2.wId⟩ :: ns, (endP, (.nd nc, 0), ops2.wId) :: as0))
                  (nc, ns.map (LS10Node.mapW φ), as0.map (LS10Arc.mapW φ)) =
                (r1.1, r1.2.1.map (LS10Node.mapW φ), r1.2.2.map (LS10Arc.mapW φ)) := by
              intro xs; induction xs with
              | nil => intro _ _ _; rfl
              | cons e es ih =>
                intro nc ns as0; rcases e with ⟨endP, pol⟩; simp only [List.foldl_cons]
                have := ih (nc + 1) (⟨nc, if pol then .ep else .en, ops1.wId⟩ :: ns) ((endP, (.nd nc, 0), ops1.wId) :: as0)
                simpa only [List.map_cons, LS10Node.mapW, LS10Arc.mapW, H.map_id] using this
            rw [hfold_era]
            simp only [Option.map_some]
            congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
            exact ls10SpliceArcs_mapW H _ _ false
          · have h1f : (ni.tag == .ep || nj.tag == .en) = false := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (ni.tag == .LA && (nj.tag == .A || nj.tag == .FR || nj.tag == .NN)) = true
            · simp only [h2, ↓reduceIte, Option.map_some]
              congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
              rw [ls10SpliceArcs_mapW H]
              cases auxPols nj.tag with
              | nil => simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id]
              | cons _ ps =>
                cases ps <;> simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id]
            · have h2f : (ni.tag == .LA && (nj.tag == .A || nj.tag == .FR || nj.tag == .NN)) = false := Bool.eq_false_iff.mpr h2
              simp only [h2f, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (ni.tag == .L && nj.tag == .FR) = true
              · simp only [h3, ↓reduceIte, Option.map_some]
                congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                rw [ls10SpliceArcs_mapW H]; simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id]
              · have h3f : (ni.tag == .L && nj.tag == .FR) = false := Bool.eq_false_iff.mpr h3
                simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : (ni.tag == .NP && nj.tag == .NN) = true
                · simp only [h4, ↓reduceIte, Option.map_some]
                  congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                  rw [ls10SpliceArcs_mapW H]; rfl
                · have h4f : (ni.tag == .NP && nj.tag == .NN) = false := Bool.eq_false_iff.mpr h4
                  simp only [h4f, Bool.false_eq_true, ↓reduceIte]
                  by_cases h5 : (ni.tag == .L && nj.tag == .NN) = true
                  · simp only [h5, ↓reduceIte, Option.map_some]
                    congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                    rw [ls10SpliceArcs_mapW H]; simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id]
                  · have h5f : (ni.tag == .L && nj.tag == .NN) = false := Bool.eq_false_iff.mpr h5
                    simp only [h5f, Bool.false_eq_true, ↓reduceIte]
                    by_cases h6 : (ni.tag == .NP && (nj.tag == .A || nj.tag == .FR || nj.tag == .N)) = true
                    · simp only [h6, ↓reduceIte]
                      have hfold_np : ∀ (xs : List ((LS10Port × Nat) × Bool)) (nc : Nat) (ns : List (LS10Node W1)) (as0 : List (LS10Arc W1)),
                          let r1 := xs.foldl (fun acc item =>
                            let (nc, ns, as0) := acc; let ((endP, slot), pol) := item
                            let tg : LS10Tag := if pol then .NP else .NN
                            (nc + 1, ⟨nc, tg, ops1.wId⟩ :: ns,
                             ((.nd nc, 0), endP, ops1.wId) :: ((.nd net.nid, slot), (.nd nc, 1), ops1.wId) :: as0)) (nc, ns, as0)
                          xs.foldl (fun acc item =>
                            let (nc, ns, as0) := acc; let ((endP, slot), pol) := item
                            let tg : LS10Tag := if pol then .NP else .NN
                            (nc + 1, ⟨nc, tg, ops2.wId⟩ :: ns,
                             ((.nd nc, 0), endP, ops2.wId) :: ((.nd net.nid, slot), (.nd nc, 1), ops2.wId) :: as0))
                            (nc, ns.map (LS10Node.mapW φ), as0.map (LS10Arc.mapW φ)) =
                          (r1.1, r1.2.1.map (LS10Node.mapW φ), r1.2.2.map (LS10Arc.mapW φ)) := by
                        intro xs; induction xs with
                        | nil => intro _ _ _; rfl
                        | cons it its ih =>
                          intro nc ns as0; rcases it with ⟨⟨endP, slot⟩, pol⟩; simp only [List.foldl_cons]
                          have := ih (nc + 1) (⟨nc, if pol then .NP else .NN, ops1.wId⟩ :: ns)
                            (((.nd nc, 0), endP, ops1.wId) :: ((.nd net.nid, slot), (.nd nc, 1), ops1.wId) :: as0)
                          simpa only [List.map_cons, LS10Node.mapW, LS10Arc.mapW, H.map_id] using this
                      have hnd0 : (⟨net.nid, nj.tag, if nj.tag == .N then φ nj.wire else ops2.wId⟩ : LS10Node W2) =
                          LS10Node.mapW φ ⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else ops1.wId⟩ := by
                        cases nj.tag <;> simp [LS10Node.mapW, H.map_id]
                      have hinit := hfold_np (List.zip (List.zip [(.sk j, 1), (.sk j, 2)] [1, 2]) (auxPols nj.tag))
                        (net.nid + 1)
                        (⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else ops1.wId⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j))
                        (((.sk i, 1), (.nd net.nid, 0), w) :: arcs)
                      simp only [List.map_cons, LS10Arc.mapW, ← hnd0] at hinit
                      rw [hinit]
                      simp only [Option.map_some]
                      congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                      exact ls10SpliceArcs_mapW H _ _ false
                    · have h6f : (ni.tag == .NP && (nj.tag == .A || nj.tag == .FR || nj.tag == .N)) = false := Bool.eq_false_iff.mpr h6
                      simp only [h6f, Bool.false_eq_true, ↓reduceIte]
                      by_cases h7 : (ni.tag == .P && (nj.tag == .FR || nj.tag == .NN)) = true
                      · simp only [h7, ↓reduceIte, Option.map_some]
                        congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                        rw [ls10SpliceArcs_mapW H]; simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id]
                      · have h7f : (ni.tag == .P && (nj.tag == .FR || nj.tag == .NN)) = false := Bool.eq_false_iff.mpr h7
                        simp only [h7f, Bool.false_eq_true, ↓reduceIte]
                        by_cases h8 : (ni.tag == .L && nj.tag == .A) = true
                        · simp only [h8, ↓reduceIte]
                          rw [← H.map_evalPt w DyadPos.one]
                          cases DyadPos.cmp (ops1.wEvalPt w DyadPos.one) DyadPos.one with
                          | gt =>
                            simp only [Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                            rw [ls10SpliceArcs_mapW H]
                            simp [LS10Net.mapW, LS10Arc.mapW, H.map_comp, H.map_lift, H.map_xGen]
                          | lt | eq =>
                            simp only [Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                            rw [ls10SpliceArcs_mapW H]
                            simp [LS10Net.mapW, LS10Arc.mapW, H.map_comp, H.map_xGen]
                        · have h8f : (ni.tag == .L && nj.tag == .A) = false := Bool.eq_false_iff.mpr h8
                          simp only [h8f, Bool.false_eq_true, ↓reduceIte]
                          by_cases h9 : (ni.tag == .P && nj.tag == .N) = true
                          · simp only [h9, ↓reduceIte]
                            rw [← H.map_evalPt ni.wire DyadPos.one, ← H.map_evalPt w (ops1.wEvalPt ni.wire DyadPos.one),
                                ← H.map_evalPt nj.wire DyadPos.one]
                            by_cases heq : (ops1.wEvalPt w (ops1.wEvalPt ni.wire DyadPos.one) == ops1.wEvalPt nj.wire DyadPos.one) = true
                            · simp only [heq, ↓reduceIte, Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                              rw [ls10SpliceArcs_mapW H]; rfl
                            · have hneq : (ops1.wEvalPt w (ops1.wEvalPt ni.wire DyadPos.one) == ops1.wEvalPt nj.wire DyadPos.one) = false :=
                                Bool.eq_false_iff.mpr heq
                              simp only [hneq, Bool.false_eq_true, ↓reduceIte, Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                              rw [ls10SpliceArcs_mapW H]
                              simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id, H.map_comp, H.map_inv]
                          · have h9f : (ni.tag == .P && nj.tag == .N) = false := Bool.eq_false_iff.mpr h9
                            simp only [h9f, Bool.false_eq_true, ↓reduceIte]
                            by_cases h10 : (ni.tag == .P && nj.tag == .A) = true
                            · simp only [h10, ↓reduceIte, Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                              rw [ls10SpliceArcs_mapW H]
                              simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id, H.map_comp]
                            · have h10f : (ni.tag == .P && nj.tag == .A) = false := Bool.eq_false_iff.mpr h10
                              simp only [h10f, Bool.false_eq_true, ↓reduceIte]
                              by_cases h11 : (ni.tag == .L && nj.tag == .N) = true
                              · simp only [h11, ↓reduceIte, Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                                rw [ls10SpliceArcs_mapW H]
                                simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id, H.map_comp, H.map_inv, H.map_lift, H.map_xInv]
                              · have h11f : (ni.tag == .L && nj.tag == .N) = false := Bool.eq_false_iff.mpr h11
                                simp only [h11f, Bool.false_eq_true, ↓reduceIte]
                                by_cases h12 : (ni.tag == .LA && nj.tag == .N) = true
                                · simp only [h12, ↓reduceIte, Option.map_some]; congr 1; rw [Prod.mk.injEq]; refine ⟨?_, rfl⟩
                                  rw [ls10SpliceArcs_mapW H]
                                  simp [LS10Net.mapW, LS10Node.mapW, LS10Arc.mapW, H.map_id, H.map_comp, H.map_inv]
                                · have h12f : (ni.tag == .LA && nj.tag == .N) = false := Bool.eq_false_iff.mpr h12
                                  simp only [h12f, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  have hstep : ∀ net : LS10Net W1,
      (ls10Step ops1 net).map (fun (n', d) => (n'.mapW φ, d)) = ls10Step ops2 (net.mapW φ) := by
    intro net; rcases net with ⟨nid, nodes, mates, todo⟩
    unfold ls10Step
    cases todo with
    | nil => rfl
    | cons p rest => exact hfire ⟨nid, nodes, mates, p :: rest⟩ p.1 p.2 rest
  have hrun : ∀ (k : Nat) (net : LS10Net W1),
      (ls10Run ops1 k net).map (fun (n', ds) => (n'.mapW φ, ds)) = ls10Run ops2 k (net.mapW φ) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro net; unfold ls10Run
      rw [← hstep net]
      cases ls10Step ops1 net with
      | none => rfl
      | some res =>
        rcases res with ⟨net', dec⟩
        simp only [Option.map_some]
        rw [← ih net']
        cases ls10Run ops1 k net' with
        | none => rfl
        | some rfin => rfl
  exact ⟨hcomp, hstep, hrun⟩

theorem symDagWireHom : WireHom symDagWireOps paWireOps SymDag.toPA where
  map_id     := rfl
  map_xGen   := rfl
  map_xInv   := rfl
  map_inv    := SymDag.toPA_invSmart
  map_lift   := SymDag.toPA_liftSmart
  map_comp   := SymDag.toPA_compSmart
  map_evalPt := fun d x => (theorem_symDag_sound d).2 x

theorem compiledWireHom : WireHom compiledWireOps paWireOps (fun w => w.dag.toPA) where
  map_id     := rfl
  map_xGen   := rfl
  map_xInv   := rfl
  map_inv    := fun w => by dsimp only [compiledWireOps, paWireOps]; rw [CompiledWire.inv_dag, SymDag.toPA_invSmart]
  map_lift   := fun w => by dsimp only [compiledWireOps, paWireOps]; rw [CompiledWire.lift_dag, SymDag.toPA_liftSmart]
  map_comp   := fun w1 w2 => by dsimp only [compiledWireOps, paWireOps]; rw [CompiledWire.comp_dag, SymDag.toPA_compSmart]
  map_evalPt := fun w x => by change evalSegSLP w.slp x = _; rw [w.hslp]; exact (theorem_symDag_sound w.dag).2 x

theorem realizedSymWireHom (realize : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f }) :
    WireHom (realizedSymWireOps realize) paWireOps SymDag.toPA where
  map_id     := rfl
  map_xGen   := rfl
  map_xInv   := rfl
  map_inv    := SymDag.toPA_invSmart
  map_lift   := SymDag.toPA_liftSmart
  map_comp   := SymDag.toPA_compSmart
  map_evalPt := fun d x => by
    change evalSegSLP (realize d.toPA).val x = d.toPA.evalPt x
    rw [theorem_evalSegSLP_sound, (realize d.toPA).property]

/-- Headline Theorem 2 (`theorem_ls10_symDag_bisimulation`):
    Exact Operational Bisimulation of BOTH `symDagWireOps` (`SymDag` + `compSegSLP_sym_auto` + `evalSegSLP`)
    AND online incremental `compiledWireOps` (`CompiledWire` cached `SegSLP`) against the exact Pure-`F+`
    `PAHomeo` reference semantics on EVERY step and EVERY active-pair `ANN`/`COMM` & `Beta` decision! -/
theorem theorem_ls10_symDag_bisimulation :
    -- (1) `SymDag` (`SegSLP` + `.affineRepeat`) exact compilation, single-step decision, & `k`-step trace bisimulation
    ((∀ (t : UTTerm) (withNfrc : Bool),
        (ls10CompileNet symDagWireOps t withNfrc).mapW SymDag.toPA = ls10CompileNet paWireOps t withNfrc) ∧
     (∀ (net : LS10Net SymDag),
        (ls10Step symDagWireOps net).map (fun (n', d) => (n'.mapW SymDag.toPA, d)) =
        ls10Step paWireOps (net.mapW SymDag.toPA)) ∧
     (∀ (k : Nat) (net : LS10Net SymDag),
        (ls10Run symDagWireOps k net).map (fun (n', ds) => (n'.mapW SymDag.toPA, ds)) =
        ls10Run paWireOps k (net.mapW SymDag.toPA))) ∧
    -- (2) Online incremental `CompiledWire` exact bisimulation (cached `SegSLP`, zero DAG re-evaluation)
    ((∀ (t : UTTerm) (withNfrc : Bool),
        (ls10CompileNet compiledWireOps t withNfrc).mapW (fun w => w.dag.toPA) = ls10CompileNet paWireOps t withNfrc) ∧
     (∀ (net : LS10Net CompiledWire),
        (ls10Step compiledWireOps net).map (fun (n', d) => (n'.mapW (fun w => w.dag.toPA), d)) =
        ls10Step paWireOps (net.mapW (fun w => w.dag.toPA))) ∧
     (∀ (k : Nat) (net : LS10Net CompiledWire),
        (ls10Run compiledWireOps k net).map (fun (n', ds) => (n'.mapW (fun w => w.dag.toPA), ds)) =
        ls10Run paWireOps k (net.mapW (fun w => w.dag.toPA)))) :=
  ⟨theorem_ls10_wireHom_bisimulation symDagWireOps paWireOps SymDag.toPA symDagWireHom,
   theorem_ls10_wireHom_bisimulation compiledWireOps paWireOps (fun w => w.dag.toPA) compiledWireHom⟩

-- =============================================================================
-- 5B. Exact Rule-by-Rule `ddMul` Accounting (`theorem_ls10_rules_ddMul_accounting`)
--     All Core Accounting Theorems Depend ONLY on `[propext, Quot.sound]`!
-- =============================================================================

/-- Parametric `SymDag` wire ops keeping identical constructive DAG constructors
    (`invSmart`, `liftSmart`, `compSmart`) while allowing ANY point evaluator `ev`. -/
def symDagOpsWithEval (ev : SymDag → DyadPos → DyadPos) : WireOps SymDag where
  wId     := .id
  wXGen   := .xGen
  wXInv   := .xInv
  wInv    := SymDag.invSmart
  wLift   := SymDag.liftSmart
  wComp   := SymDag.compSmart
  wEvalPt := ev

def nodesMaxDDMul (M : GlobalCompMeasure) (delta : Nat) (ns : List (LS10Node SymDag)) : Nat :=
  ns.foldl (fun acc nd => max acc (nd.wire.ddMul M delta)) 0

def arcsMaxDDMul (M : GlobalCompMeasure) (delta : Nat) (as0 : List (LS10Arc SymDag)) : Nat :=
  as0.foldl (fun acc e => max acc (e.2.2.ddMul M delta)) 0

def netMaxDDMul (M : GlobalCompMeasure) (delta : Nat) (net : LS10Net SymDag) : Nat :=
  max (nodesMaxDDMul M delta net.nodes) (arcsMaxDDMul M delta net.mates)

def nodesMaxHeight (ns : List (LS10Node SymDag)) : Nat :=
  ns.foldl (fun acc nd => max acc nd.wire.height) 0

def arcsMaxHeight (as0 : List (LS10Arc SymDag)) : Nat :=
  as0.foldl (fun acc e => max acc e.2.2.height) 0

def netMaxHeight (net : LS10Net SymDag) : Nat :=
  max (nodesMaxHeight net.nodes) (arcsMaxHeight net.mates)

def netAllBaseAtoms (net : LS10Net SymDag) : Prop :=
  (∀ nd ∈ net.nodes, nd.wire.allBaseAtoms) ∧ (∀ e ∈ net.mates, e.2.2.allBaseAtoms)

/-- Standard 1-to-1 interaction-net mate well-formedness (no self-loops, unique mate, symmetric). -/
def MatesWellFormed {W : Type} (mates : List (LS10Arc W)) : Prop :=
  (∀ e ∈ mates, e.1 ≠ e.2.1) ∧
  (∀ e1 ∈ mates, ∀ e2 ∈ mates, e1.1 = e2.1 → e1.2.1 = e2.2.1) ∧
  (∀ e1 ∈ mates, ∀ e2 ∈ mates, e1.2.1 = e2.2.1 → e1.1 = e2.1) ∧
  (∀ a b w, (a, b, w) ∈ mates → ∃ w', (b, a, w') ∈ mates)

-- Generic `foldl max` helpers (100% constructive, zero `Classical.choice`!)
theorem foldl_max_init_le {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_le_iff {α : Type} (f : α → Nat) (l : List α) (init B : Nat) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B ↔ init ≤ B ∧ ∀ x ∈ l, f x ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    constructor
    · intro ⟨hmax, hall⟩
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hmax, fun y hy => ?_⟩
      rcases hy with rfl | hys
      · exact Nat.le_trans (Nat.le_max_right _ _) hmax
      · exact hall y hys
    · intro ⟨hi, hall⟩
      exact ⟨Nat.max_le.mpr ⟨hi, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩

theorem foldl_max_mem_le {α : Type} (f : α → Nat) (l : List α) (init : Nat) {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init :=
  ((foldl_max_le_iff f l init _).mp (Nat.le_refl _)).2 x hx

theorem netMaxDDMul_le_iff (M : GlobalCompMeasure) (delta : Nat) (net : LS10Net SymDag) (D : Nat) :
    netMaxDDMul M delta net ≤ D ↔
    (∀ nd ∈ net.nodes, nd.wire.ddMul M delta ≤ D) ∧
    (∀ e ∈ net.mates, e.2.2.ddMul M delta ≤ D) := by
  unfold netMaxDDMul nodesMaxDDMul arcsMaxDDMul
  rw [Nat.max_le, foldl_max_le_iff, foldl_max_le_iff]
  simp

theorem netMaxHeight_le_iff (net : LS10Net SymDag) (H : Nat) :
    netMaxHeight net ≤ H ↔
    (∀ nd ∈ net.nodes, nd.wire.height ≤ H) ∧
    (∀ e ∈ net.mates, e.2.2.height ≤ H) := by
  unfold netMaxHeight nodesMaxHeight arcsMaxHeight
  rw [Nat.max_le, foldl_max_le_iff, foldl_max_le_iff]
  simp

theorem mem_of_lookupNode {W : Type} {ns : List (LS10Node W)} {i : Nat} {nd : LS10Node W}
    (h : ls10LookupNode ns i = some nd) : nd ∈ ns := by
  induction ns with
  | nil => cases h
  | cons x xs ih =>
    unfold ls10LookupNode at h
    by_cases hx : (x.id == i) = true
    · simp [hx] at h; subst h; exact List.Mem.head _
    · have hxf : (x.id == i) = false := Bool.eq_false_iff.mpr hx
      simp [hxf] at h; exact List.Mem.tail _ (ih h)

theorem mem_of_lookupMate {W : Type} {ms : List (LS10Arc W)} {p q : LS10Port} {w : W}
    (h : ls10LookupMate ms p = some (q, w)) : (p, q, w) ∈ ms := by
  induction ms with
  | nil => cases h
  | cons e es ih =>
    rcases e with ⟨a, b, ew⟩
    unfold ls10LookupMate at h
    by_cases ha : (a == p) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hap : a = p := beq_iff_eq.mp ha
      rcases h with ⟨rfl, rfl⟩; subst hap; exact List.Mem.head _
    · have haf : (a == p) = false := Bool.eq_false_iff.mpr ha
      simp [haf] at h; exact List.Mem.tail _ (ih h)

theorem mem_of_find?_some {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; injection h with hxa; subst hxa; exact ⟨List.Mem.head _, hpx⟩
    | false =>
      rw [hpx] at h
      rcases ih h with ⟨hm, hp⟩
      exact ⟨List.Mem.tail _ hm, hp⟩

theorem mem_ls10BuildAdj {ev : SymDag → DyadPos → DyadPos} (arcs : List (LS10Arc SymDag)) (e : LS10Arc SymDag) :
    e ∈ ls10BuildAdj (symDagOpsWithEval ev) arcs ↔
    e ∈ arcs ∨ ∃ a b w, (a, b, w) ∈ arcs ∧ e = (b, a, w.invSmart) := by
  unfold ls10BuildAdj
  have hgen : ∀ (xs acc : List (LS10Arc SymDag)),
      e ∈ xs.foldl (fun adj (a, b, w) => (a, b, w) :: (b, a, w.invSmart) :: adj) acc ↔
      e ∈ acc ∨ e ∈ xs ∨ ∃ a b w, (a, b, w) ∈ xs ∧ e = (b, a, w.invSmart) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; rcases x with ⟨a, b, w⟩
      simp only [List.foldl_cons, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with (rfl | rfl | hacc) | hxs | ⟨a', b', w', hmem, heq⟩
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inr ⟨a, b, w, Or.inl rfl, rfl⟩)
        · exact Or.inl hacc
        · exact Or.inr (Or.inl (Or.inr hxs))
        · exact Or.inr (Or.inr ⟨a', b', w', Or.inr hmem, heq⟩)
      · intro h
        rcases h with hacc | (rfl | hxs) | ⟨a', b', w', hmem, heq⟩
        · exact Or.inl (Or.inr (Or.inr hacc))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl hxs)
        · rcases hmem with h1 | h2
          · injection h1 with ha hb; subst ha; injection hb with hb' hw; subst hb'; subst hw
            exact Or.inl (Or.inr (Or.inl heq))
          · exact Or.inr (Or.inr ⟨a', b', w', h2, heq⟩)
  simpa using hgen arcs []

theorem length_ls10BuildAdj {W : Type} (ops : WireOps W) (arcs : List (LS10Arc W)) :
    (ls10BuildAdj ops arcs).length = 2 * arcs.length := by
  unfold ls10BuildAdj
  have hgen : ∀ (xs acc : List (LS10Arc W)),
      (xs.foldl (fun adj (a, b, w) => (a, b, w) :: (b, a, ops.wInv w) :: adj) acc).length =
      acc.length + 2 * xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; rcases x with ⟨a, b, w⟩
      simp only [List.foldl_cons, List.length_cons, ih]; omega
  simpa using hgen arcs []

/-- Exact structural condition characterizing `Era`, `LAppPush`, and `DupComm` splicing:
    every patch edge has wire `.id` and bridges a socket to a non-socket, and every outer
    edge entering a socket `sk` has ONLY patch edges leaving `sk` toward any other port! -/
def IdPatchAdj (M : GlobalCompMeasure) (delta D : Nat) (adj : List (LS10Arc SymDag)) : Prop :=
  ∀ e ∈ adj,
    (e.2.2 = .id ∧ (isSkPort e.1 = false ∨ isSkPort e.2.1 = false)) ∨
    (e.2.2.ddMul M delta ≤ D ∧
      ∀ e' ∈ adj, isSkPort e.2.1 = true → e'.1 = e.2.1 → e'.2.1 ≠ e.1 →
        e'.2.2 = .id ∧ isSkPort e'.2.1 = false)

/-- Key 12-line lemma: under `IdPatchAdj`, `ls10SpliceWalk` NEVER composes two non-`.id` wires,
    so EVERY spliced wire preserves `ddMul ≤ D` (`+0` unconditionally!). -/
theorem ls10SpliceWalk_idPatch_ddMul
    (M : GlobalCompMeasure) (delta D : Nat) (ev : SymDag → DyadPos → DyadPos)
    (adj : List (LS10Arc SymDag)) (hadj : IdPatchAdj M delta D adj) :
    ∀ (fuel : Nat) (prev cur : LS10Port) (w : SymDag),
      (w = .id ∨
        (w.ddMul M delta ≤ D ∧
         ∀ e' ∈ adj, isSkPort cur = true → e'.1 = cur → e'.2.1 ≠ prev →
           e'.2.2 = .id ∧ isSkPort e'.2.1 = false)) →
      (ls10SpliceWalk (symDagOpsWithEval ev) fuel adj prev cur w).2.ddMul M delta ≤ D := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _ w hw
    rcases hw with rfl | ⟨hd, _⟩
    · simp [ls10SpliceWalk, SymDag.ddMul_id]
    · exact hd
  | succ fuel ih =>
    intro prev cur w hw
    unfold ls10SpliceWalk
    by_cases hsk : (!isSkPort cur) = true
    · simp only [hsk, ↓reduceIte]
      rcases hw with rfl | ⟨hd, _⟩
      · simp [SymDag.ddMul_id]
      · exact hd
    · have hskf : (!isSkPort cur) = false := Bool.eq_false_iff.mpr hsk
      have hskt : isSkPort cur = true := by cases h : isSkPort cur <;> simp [h] at hskf ⊢
      simp only [hskf, Bool.false_eq_true, ↓reduceIte]
      cases hf : adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none =>
        rcases hw with rfl | ⟨hd, _⟩
        · simp [SymDag.ddMul_id]
        · exact hd
      | some e' =>
        rcases mem_of_find?_some hf with ⟨he'mem, hpred⟩
        have he'1 : e'.1 = cur := by
          cases h1 : (e'.1 == cur) <;> simp [h1] at hpred; exact beq_iff_eq.mp h1
        have he'2 : e'.2.1 ≠ prev := by
          cases h1 : (e'.1 == cur) <;> simp [h1] at hpred
          intro heq; subst heq; simp at hpred
        rcases hw with rfl | ⟨hd, huniq⟩
        · change (ls10SpliceWalk (symDagOpsWithEval ev) fuel adj cur e'.2.1 (SymDag.compSmart .id e'.2.2)).2.ddMul M delta ≤ D
          simp only [SymDag.compSmart]
          rcases hadj e' he'mem with ⟨hid, _⟩ | ⟨hdd, hnext⟩
          · exact ih cur e'.2.1 e'.2.2 (Or.inl hid)
          · refine ih cur e'.2.1 e'.2.2 (Or.inr ⟨hdd, fun e'' hm hsk2 h1' h2' => ?_⟩)
            rw [← he'1] at h2'
            exact hnext e'' hm hsk2 h1' h2'
        · rcases huniq e' he'mem hskt he'1 he'2 with ⟨he'id, hdst_nonsk⟩
          change (ls10SpliceWalk (symDagOpsWithEval ev) fuel adj cur e'.2.1 (SymDag.compSmart w e'.2.2)).2.ddMul M delta ≤ D
          rw [he'id]
          have hcomp_id : SymDag.compSmart w .id = w := by cases w <;> rfl
          rw [hcomp_id]
          refine ih cur e'.2.1 w (Or.inr ⟨hd, fun _ _ hsk2 _ _ => ?_⟩)
          rw [hdst_nonsk] at hsk2; cases hsk2

/-- Helper proving `ls10SpliceArcs` preserves `ddMul ≤ D` whenever `direct` has `ddMul ≤ D`
    and `ls10BuildAdj sockArcs` satisfies `IdPatchAdj M delta D`! -/
theorem ls10SpliceArcs_idPatch_ddMul
    (M : GlobalCompMeasure) (delta D : Nat) (ev : SymDag → DyadPos → DyadPos)
    (net : LS10Net SymDag) (arcs : List (LS10Arc SymDag))
    (hnet : netMaxDDMul M delta net ≤ D)
    (hdir : ∀ e ∈ arcs, isSkPort e.1 = false → isSkPort e.2.1 = false → e.2.2.ddMul M delta ≤ D)
    (hadj : IdPatchAdj M delta D (ls10BuildAdj (symDagOpsWithEval ev)
              (arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)))) :
    netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev) net arcs false) ≤ D := by
  have hlink : ∀ (n : LS10Net SymDag) (a b : LS10Port) (w : SymDag),
      netMaxDDMul M delta n ≤ D → w.ddMul M delta ≤ D →
      netMaxDDMul M delta (ls10LinkPorts (symDagOpsWithEval ev) n a b w) ≤ D := by
    intro n a b w hn hw
    unfold ls10LinkPorts
    by_cases hab : (a == b) = true
    · simp [hab, hn]
    · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
      simp only [habf, Bool.false_eq_true, ↓reduceIte]
      rw [netMaxDDMul_le_iff] at hn ⊢
      refine ⟨hn.1, fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | hm
      · exact hw
      · change w.invSmart.ddMul M delta ≤ D; rw [SymDag.ddMul_invSmart]; exact hw
      · exact hn.2 e hm
  have hfold_dir : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
      netMaxDDMul M delta n ≤ D → (∀ e ∈ xs, e.2.2.ddMul M delta ≤ D) →
      netMaxDDMul M delta (xs.foldl (fun n (a, b, w) => ls10LinkPorts (symDagOpsWithEval ev) n a b w) n) ≤ D := by
    intro xs; induction xs with
    | nil => intro n hn _; exact hn
    | cons x xs ih =>
      intro n hn hall; rcases x with ⟨a, b, w⟩
      simp only [List.foldl_cons]
      exact ih _ (hlink n a b w hn (hall _ (List.Mem.head _))) (fun e he => hall e (List.Mem.tail _ he))
  let adj := ls10BuildAdj (symDagOpsWithEval ev) (arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1))
  have hstep_sp : ∀ (n : LS10Net SymDag) (st : LS10Arc SymDag),
      netMaxDDMul M delta n ≤ D → st ∈ adj →
      netMaxDDMul M delta (ls10SpliceStep (symDagOpsWithEval ev) adj n st) ≤ D := by
    intro n st hn hst
    rcases st with ⟨a, cur0, w0⟩
    unfold ls10SpliceStep
    dsimp only
    cases ls10LookupMate n.mates a with
    | some _ => exact hn
    | none =>
      dsimp only
      have hwF : (ls10SpliceWalk (symDagOpsWithEval ev) (adj.length + 1) adj a cur0 w0).2.ddMul M delta ≤ D := by
        apply ls10SpliceWalk_idPatch_ddMul M delta D ev adj hadj
        rcases hadj (a, cur0, w0) hst with ⟨hid, _⟩ | ⟨hdd, hnext⟩
        · exact Or.inl hid
        · exact Or.inr ⟨hdd, hnext⟩
      exact hlink n a _ _ hn hwF
  have hfold_sp : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
      netMaxDDMul M delta n ≤ D → (∀ st ∈ xs, st ∈ adj) →
      netMaxDDMul M delta (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ D := by
    intro xs; induction xs with
    | nil => intro n hn _; exact hn
    | cons x xs ih =>
      intro n hn hall; simp only [List.foldl_cons]
      exact ih _ (hstep_sp n x hn (hall x (List.Mem.head _))) (fun st hs => hall st (List.Mem.tail _ hs))
  unfold ls10SpliceArcs
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply hfold_sp
  · apply hfold_dir _ net hnet
    intro e he
    have hf := List.mem_filter.mp he
    have h1 : isSkPort e.1 = false := by cases h : isSkPort e.1; { rfl }; { simp [h] at hf }
    have h2 : isSkPort e.2.1 = false := by cases h : isSkPort e.2.1; { rfl }; { simp [h] at hf }
    exact hdir e hf.1 h1 h2
  · intro st hst; exact (List.mem_filter.mp hst).1

/-- Exact uniqueness of socket endpoints in `outerArcs` produced by `ls10LiftAux` under `MatesWellFormed`! -/
def SocketDisjointArcs {W : Type} (arcs : List (LS10Arc W)) : Prop :=
  (∀ e ∈ arcs, e.1 ≠ e.2.1) ∧
  (∀ p q1 w1 q2 w2, (p, q1, w1) ∈ arcs → (p, q2, w2) ∈ arcs → isSkPort p = true → q1 = q2) ∧
  (∀ p1 q w1 p2 w2, (p1, q, w1) ∈ arcs → (p2, q, w2) ∈ arcs → isSkPort q = true → p1 = p2) ∧
  (∀ p q1 w1 p2 w2, (p, q1, w1) ∈ arcs → (p2, p, w2) ∈ arcs → isSkPort p = true → False)

theorem idPatchAdj_of_socketDisjoint
    (M : GlobalCompMeasure) (delta D : Nat) (ev : SymDag → DyadPos → DyadPos)
    (patchArcs outerArcs : List (LS10Arc SymDag))
    (hpatch : ∀ e ∈ patchArcs, e.2.2 = .id ∧
      ((isSkPort e.1 = true ∧ isSkPort e.2.1 = false) ∨ (isSkPort e.1 = false ∧ isSkPort e.2.1 = true)))
    (houter_dd : ∀ e ∈ outerArcs, e.2.2.ddMul M delta ≤ D)
    (houter_disj : SocketDisjointArcs outerArcs) :
    IdPatchAdj M delta D (ls10BuildAdj (symDagOpsWithEval ev) (patchArcs ++ outerArcs)) := by
  intro e he
  rw [mem_ls10BuildAdj] at he
  have hmem_patch_edge : ∀ e' : LS10Arc SymDag,
      (e' ∈ patchArcs ∨ ∃ a b w, (a, b, w) ∈ patchArcs ∧ e' = (b, a, w.invSmart)) →
      e'.2.2 = .id ∧ (isSkPort e'.1 = false ∨ isSkPort e'.2.1 = false) := by
    intro e' hp
    rcases hp with hm | ⟨a, b, w, hm, rfl⟩
    · rcases hpatch e' hm with ⟨hid, hsk⟩
      refine ⟨hid, ?_⟩; rcases hsk with ⟨_, h2⟩ | ⟨h1, _⟩ ; { exact Or.inr h2 }; { exact Or.inl h1 }
    · rcases hpatch (a, b, w) hm with ⟨hid, hsk⟩
      dsimp only at hid hsk ⊢; rw [hid]
      refine ⟨rfl, ?_⟩; rcases hsk with ⟨_, h2⟩ | ⟨h1, _⟩ ; { exact Or.inl h2 }; { exact Or.inr h1 }
  have houter_only : ∀ u v w, ((u, v, w) ∈ outerArcs ∨ (v, u, w) ∈ outerArcs) →
      ∀ e' ∈ ls10BuildAdj (symDagOpsWithEval ev) (patchArcs ++ outerArcs),
      isSkPort v = true → e'.1 = v → e'.2.1 ≠ u →
      e'.2.2 = .id ∧ isSkPort e'.2.1 = false := by
    intro u v w huv e' he' hskv he'1 he'2
    rw [mem_ls10BuildAdj] at he'
    rcases he' with hdir | ⟨a, b, w', hrev, rfl⟩
    · rcases List.mem_append.mp hdir with hp | ho
      · rcases hmem_patch_edge e' (Or.inl hp) with ⟨hid, hns⟩
        rw [he'1, hskv] at hns
        rcases hns with hc | h2
        · cases hc
        · exact ⟨hid, h2⟩
      · exfalso
        rcases e' with ⟨e1, e2, ew⟩; dsimp only at he'1 he'2; subst e1
        rcases huv with h1 | h2
        · exact houter_disj.2.2.2 v e2 ew u w ho h1 hskv
        · exact he'2 (houter_disj.2.1 v e2 ew u w ho h2 hskv)
    · dsimp only at he'1 he'2; subst he'1
      rcases List.mem_append.mp hrev with hp | ho
      · rcases hmem_patch_edge (b, a, w'.invSmart) (Or.inr ⟨a, b, w', hp, rfl⟩) with ⟨hid, hns⟩
        dsimp only at hid hns; rw [hskv] at hns
        rcases hns with hc | h2
        · cases hc
        · exact ⟨hid, h2⟩
      · exfalso
        rcases huv with h1 | h2
        · exact he'2 (houter_disj.2.2.1 a b w' u w ho h1 hskv)
        · exact houter_disj.2.2.2 b u w a w' h2 ho hskv
  rcases he with hdir | ⟨a, b, w, hrev, rfl⟩
  · rcases List.mem_append.mp hdir with hp | ho
    · exact Or.inl (hmem_patch_edge e (Or.inl hp))
    · rcases e with ⟨u, v, w⟩
      exact Or.inr ⟨houter_dd (u, v, w) ho, houter_only u v w (Or.inl ho)⟩
  · rcases List.mem_append.mp hrev with hp | ho
    · exact Or.inl (hmem_patch_edge (b, a, w.invSmart) (Or.inr ⟨a, b, w, hp, rfl⟩))
    · refine Or.inr ⟨?_, houter_only b a w (Or.inr ho)⟩
      dsimp only; rw [SymDag.ddMul_invSmart]; exact houter_dd (a, b, w) ho

-- Executable Super-Delta Event Counter for ALL 25 Tag Pairs (100% Constructive, Zero `Classical.choice`!)
def ls10SpliceWalkCount (M : GlobalCompMeasure) (delta : Nat) :
    Nat → List (LS10Arc SymDag) → LS10Port → LS10Port → SymDag → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, adj, prev, cur, w =>
    if !isSkPort cur then 0
    else
      match adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none => 0
      | some (_, dst, v) =>
        let inc := if isSuperDeltaOverlap M delta w v then 1 else 0
        inc + ls10SpliceWalkCount M delta fuel adj cur dst (SymDag.compSmart w v)

theorem ls10SpliceWalk_ddMul_le_count
    (M : GlobalCompMeasure) (delta D : Nat) (ev : SymDag → DyadPos → DyadPos)
    (adj : List (LS10Arc SymDag)) (hadj : ∀ e ∈ adj, e.2.2.ddMul M delta ≤ D) :
    ∀ (fuel : Nat) (prev cur : LS10Port) (w : SymDag),
      (ls10SpliceWalk (symDagOpsWithEval ev) fuel adj prev cur w).2.ddMul M delta ≤
      max D (w.ddMul M delta) + ls10SpliceWalkCount M delta fuel adj prev cur w := by
  intro fuel; induction fuel with
  | zero => intro _ _ w; simp [ls10SpliceWalk, ls10SpliceWalkCount]; omega
  | succ fuel ih =>
    intro prev cur w
    unfold ls10SpliceWalk ls10SpliceWalkCount
    by_cases hsk : (!isSkPort cur) = true
    · simp only [hsk, ↓reduceIte]; omega
    · have hskf : (!isSkPort cur) = false := Bool.eq_false_iff.mpr hsk
      simp only [hskf, Bool.false_eq_true, ↓reduceIte]
      cases hf : adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none => dsimp only; omega
      | some e' =>
        rcases mem_of_find?_some hf with ⟨he'mem, _⟩
        rcases e' with ⟨e1, dst, v⟩
        have hv : v.ddMul M delta ≤ D := hadj (e1, dst, v) he'mem
        have hrec := ih cur dst (SymDag.compSmart w v)
        have hcmp := SymDag.ddMul_compSmart_exact M delta w v
        dsimp only [symDagOpsWithEval] at hrec ⊢
        cases hsp : isSuperDeltaOverlap M delta w v <;> simp only [hsp, ↓reduceIte, Bool.false_eq_true] at hcmp ⊢ <;> omega

def ls10SpliceArcsMaxSuper (M : GlobalCompMeasure) (delta : Nat) (ev : SymDag → DyadPos → DyadPos)
    (arcs : List (LS10Arc SymDag)) (cm : Bool) : Nat :=
  let sockArcs := if cm then arcs else arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
  let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
  let starts := adj.filter (fun e => !isSkPort e.1)
  starts.foldl (fun acc st => max acc (ls10SpliceWalkCount M delta (adj.length + 1) adj st.1 st.2.1 st.2.2)) 0

theorem ls10SpliceArcs_ddMul_le_add_maxSuper
    (M : GlobalCompMeasure) (delta D : Nat) (ev : SymDag → DyadPos → DyadPos)
    (net : LS10Net SymDag) (arcs : List (LS10Arc SymDag)) (cm : Bool)
    (hnet : netMaxDDMul M delta net ≤ D)
    (harcs : ∀ e ∈ arcs, e.2.2.ddMul M delta ≤ D) :
    netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev) net arcs cm) ≤
    D + ls10SpliceArcsMaxSuper M delta ev arcs cm := by
  let S := ls10SpliceArcsMaxSuper M delta ev arcs cm
  have hlink : ∀ (n : LS10Net SymDag) (a b : LS10Port) (w : SymDag) (B : Nat),
      netMaxDDMul M delta n ≤ B → w.ddMul M delta ≤ B →
      netMaxDDMul M delta (ls10LinkPorts (symDagOpsWithEval ev) n a b w) ≤ B := by
    intro n a b w B hn hw
    unfold ls10LinkPorts
    by_cases hab : (a == b) = true
    · simp [hab, hn]
    · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
      simp only [habf, Bool.false_eq_true, ↓reduceIte]
      rw [netMaxDDMul_le_iff] at hn ⊢
      refine ⟨hn.1, fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | hm
      · exact hw
      · change w.invSmart.ddMul M delta ≤ B; rw [SymDag.ddMul_invSmart]; exact hw
      · exact hn.2 e hm
  have hfold_dir : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
      netMaxDDMul M delta n ≤ D + S → (∀ e ∈ xs, e.2.2.ddMul M delta ≤ D + S) →
      netMaxDDMul M delta (xs.foldl (fun n (a, b, w) => ls10LinkPorts (symDagOpsWithEval ev) n a b w) n) ≤ D + S := by
    intro xs; induction xs with
    | nil => intro n hn _; exact hn
    | cons x xs ih =>
      intro n hn hall; rcases x with ⟨a, b, w⟩
      simp only [List.foldl_cons]
      exact ih _ (hlink n a b w (D + S) hn (hall _ (List.Mem.head _))) (fun e he => hall e (List.Mem.tail _ he))
  let sockArcs := if cm then arcs else arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
  let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
  let starts := adj.filter (fun e => !isSkPort e.1)
  have hadj_dd : ∀ e ∈ adj, e.2.2.ddMul M delta ≤ D := by
    intro e he; rw [mem_ls10BuildAdj] at he
    have hs : ∀ x ∈ sockArcs, x.2.2.ddMul M delta ≤ D := by
      intro x hx; cases cm with
      | true => exact harcs x hx
      | false => exact harcs x (List.mem_filter.mp hx).1
    rcases he with hm | ⟨a, b, w, hm, rfl⟩
    · exact hs e hm
    · dsimp only; rw [SymDag.ddMul_invSmart]; exact hs (a, b, w) hm
  have hfold_sp : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
      netMaxDDMul M delta n ≤ D + S → (∀ st ∈ xs, st ∈ starts) →
      netMaxDDMul M delta (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ D + S := by
    intro xs; induction xs with
    | nil => intro n hn _; exact hn
    | cons x xs ih =>
      intro n hn hall
      simp only [List.foldl_cons]
      apply ih
      · rcases x with ⟨a, cur0, w0⟩
        unfold ls10SpliceStep; dsimp only
        cases ls10LookupMate n.mates a with
        | some _ => exact hn
        | none =>
          dsimp only
          have hst_mem : (a, cur0, w0) ∈ starts := hall _ (List.Mem.head _)
          have hst_adj : (a, cur0, w0) ∈ adj := (List.mem_filter.mp hst_mem).1
          have hw0 : w0.ddMul M delta ≤ D := hadj_dd _ hst_adj
          have hcnt : ls10SpliceWalkCount M delta (adj.length + 1) adj a cur0 w0 ≤ S :=
            foldl_max_mem_le (fun st => ls10SpliceWalkCount M delta (adj.length + 1) adj st.1 st.2.1 st.2.2) starts 0 hst_mem
          have hwalk := ls10SpliceWalk_ddMul_le_count M delta D ev adj hadj_dd (adj.length + 1) a cur0 w0
          exact hlink n a _ _ (D + S) hn (by omega)
      · intro st hs; exact hall st (List.Mem.tail _ hs)
  unfold ls10SpliceArcs
  cases cm with
  | true =>
    simp only [↓reduceIte, List.foldl_nil]
    exact hfold_sp starts net (by omega) (fun _ h => h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hfold_sp starts _ _ (fun _ h => h)
    apply hfold_dir _ net (by omega)
    intro e he; have := harcs e (List.mem_filter.mp he).1; omega

/-- Exact per-step `superDelta` bound classifying EVERY `LS10` rule:
    `stepRuleSuperDelta` = max super-delta hits in the rule's own node/patch formulas,
    plus `ls10SpliceArcsMaxSuper` for socket splicing! -/
def ls10StepSuperDelta (M : GlobalCompMeasure) (delta : Nat) (ev : SymDag → DyadPos → DyadPos)
    (net : LS10Net SymDag) (i j : Nat) : Nat :=
  match ls10LookupNode net.nodes i, ls10LookupNode net.nodes j, ls10LookupMate net.mates (.nd i, 0) with
  | some ni, some nj, some (_, w) =>
    let a := ni.tag; let wa := ni.wire; let b := nj.tag; let wb := nj.wire
    let mates0 := net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))
    let (mates1, arcs1) := ls10LiftAux i j i a mates0 []
    let (_, arcs) := ls10LiftAux i j j b mates1 arcs1
    let l1 : LS10Port := (.sk i, 1); let l2 : LS10Port := (.sk i, 2)
    let r1 : LS10Port := (.sk j, 1); let r2 : LS10Port := (.sk j, 2)
    if a == .ep || b == .en then 0
    else if a == .LA && (b == .A || b == .FR || b == .NN) then 0
    else if a == .L && b == .FR then
      ls10SpliceArcsMaxSuper M delta ev ([((.nd net.nid, 0), r1, w), (l1, (.nd net.nid, 1), .id), (l2, (.nd net.nid, 2), .id)] ++ arcs) false
    else if a == .NP && b == .NN then
      ls10SpliceArcsMaxSuper M delta ev ((l1, r1, w) :: arcs) false
    else if a == .L && b == .NN then
      let c0 := net.nid
      ls10SpliceArcsMaxSuper M delta ev
        ([((.nd c0, 0), r1, w), (l1, (.nd (c0+1), 0), .id), (l2, (.nd (c0+2), 0), .id),
          ((.nd (c0+1), 1), (.nd c0, 1), .id), ((.nd (c0+2), 1), (.nd c0, 2), .id)] ++ arcs) false
    else if a == .NP && (b == .A || b == .FR || b == .N) then
      let c0 := net.nid
      let (_, _, acs) :=
        (List.zip (List.zip [r1, r2] [1, 2]) (auxPols b)).foldl
          (fun (acc : Nat × List (LS10Node SymDag) × List (LS10Arc SymDag)) (item : (LS10Port × Nat) × Bool) =>
            let (nc, ns, as0) := acc; let ((endP, slot), pol) := item
            (nc + 1, ⟨nc, if pol then .NP else .NN, .id⟩ :: ns,
             ((.nd nc, 0), endP, .id) :: ((.nd c0, slot), (.nd nc, 1), .id) :: as0))
          (c0 + 1, [], (l1, (.nd c0, 0), w) :: arcs)
      ls10SpliceArcsMaxSuper M delta ev acs false
    else if a == .P && (b == .FR || b == .NN) then
      let c0 := net.nid
      ls10SpliceArcsMaxSuper M delta ev
        ([(l1, (.nd c0, 0), .id), (l2, (.nd (c0+1), 0), .id), ((.nd (c0+2), 0), r1, w),
          ((.nd c0, 1), (.nd (c0+2), 1), .id), ((.nd (c0+1), 1), (.nd (c0+2), 2), .id)] ++ arcs) false
    else if a == .L && b == .A then
      match DyadPos.cmp (ev w DyadPos.one) DyadPos.one with
      | .gt =>
        let rHit := if isSuperDeltaOverlap M delta w.liftSmart .xGen then 1 else 0
        let v := SymDag.compSmart w.liftSmart .xGen
        rHit + ls10SpliceArcsMaxSuper M delta ev ((l1, r1, v) :: (l2, r2, v) :: arcs) false
      | _ =>
        let rHit := if isSuperDeltaOverlap M delta .xGen w then 1 else 0
        let v := SymDag.compSmart .xGen w
        rHit + ls10SpliceArcsMaxSuper M delta ev ((l1, r1, v) :: (l2, r2, v) :: arcs) false
    else if a == .P && b == .N then
      if ev w (ev wa DyadPos.one) == ev wb DyadPos.one then
        ls10SpliceArcsMaxSuper M delta ev ((l1, r1, w) :: (l2, r2, w) :: arcs) false
      else
        if isSuperDeltaOverlap M delta wb w.invSmart || isSuperDeltaOverlap M delta wa w then 1 else 0
    else if a == .P && b == .A then
      let rHit := if isSuperDeltaOverlap M delta wa w then 1 else 0
      let c0 := net.nid
      let sHit := ls10SpliceArcsMaxSuper M delta ev
        ([(l1, (.nd c0, 0), w), (l2, (.nd (c0+1), 0), w),
          ((.nd (c0+2), 0), r1, .id), ((.nd (c0+3), 0), r2, .id),
          ((.nd c0, 1), (.nd (c0+2), 1), .id), ((.nd c0, 2), (.nd (c0+3), 1), .id),
          ((.nd (c0+1), 1), (.nd (c0+2), 2), .id), ((.nd (c0+1), 2), (.nd (c0+3), 2), .id)] ++ arcs) false
      max rHit sHit
    else if a == .L && b == .N then
      let u := SymDag.compSmart wb w.invSmart
      let rHit := (if isSuperDeltaOverlap M delta wb w.invSmart then 1 else 0) +
                  (if isSuperDeltaOverlap M delta .xInv u.liftSmart then 1 else 0)
      let c0 := net.nid
      let sHit := ls10SpliceArcsMaxSuper M delta ev
        ([((.nd c0, 0), r1, w), ((.nd (c0+1), 0), r2, w),
          (l1, (.nd (c0+2), 0), .id), (l2, (.nd (c0+3), 0), .id),
          ((.nd (c0+2), 1), (.nd c0, 1), .id), ((.nd (c0+2), 2), (.nd (c0+1), 1), .id),
          ((.nd (c0+3), 1), (.nd c0, 2), .id), ((.nd (c0+3), 2), (.nd (c0+1), 2), .id)] ++ arcs) false
      max rHit sHit
    else if a == .LA && b == .N then
      let rHit := if isSuperDeltaOverlap M delta wb w.invSmart then 1 else 0
      let c0 := net.nid
      let sHit := ls10SpliceArcsMaxSuper M delta ev
        ([((.nd c0, 0), r1, w), ((.nd (c0+1), 0), r2, w),
          (l1, (.nd (c0+2), 0), .id), (l2, (.nd (c0+3), 0), .id),
          ((.nd (c0+2), 1), (.nd c0, 1), .id), ((.nd (c0+2), 2), (.nd (c0+1), 1), .id),
          ((.nd (c0+3), 1), (.nd c0, 2), .id), ((.nd (c0+3), 2), (.nd (c0+1), 2), .id)] ++ arcs) false
      max rHit sHit
    else 0
  | _, _, _ => 0

/-- Headline Theorem 3 (`theorem_ls10_rules_ddMul_accounting`):
    EXACT Constructive Zero-`Classical.choice` (`[propext, Quot.sound]` only!) Rule-by-Rule `ddMul`
    Accounting across ALL 10 Tags / 14 Rule Classes / 25 Active Pairs of `LS10`! -/
theorem theorem_ls10_rules_ddMul_accounting
    (M : GlobalCompMeasure) (delta : Nat) (ev : SymDag → DyadPos → DyadPos) :
    -- (1) Pure wire laws: base atoms have `ddMul = 0`; `invSmart`, `liftSmart`, & `id`-comp are strictly `+0`
    (SymDag.id.ddMul M delta = 0 ∧ SymDag.xGen.ddMul M delta = 0 ∧ SymDag.xInv.ddMul M delta = 0 ∧
     (∀ d : SymDag, d.invSmart.ddMul M delta = d.ddMul M delta) ∧
     (∀ d : SymDag, d.liftSmart.ddMul M delta = d.ddMul M delta) ∧
     (∀ d : SymDag, (SymDag.compSmart .id d).ddMul M delta = d.ddMul M delta) ∧
     (∀ d : SymDag, (SymDag.compSmart d .id).ddMul M delta = d.ddMul M delta)) ∧
    -- (2) Exact single-event isolation: `compSmart d1 d2` increments ONLY iff `isSuperDeltaOverlap M delta d1 d2 = true`!
    (∀ d1 d2, (SymDag.compSmart d1 d2).ddMul M delta =
      max (d1.ddMul M delta) (d2.ddMul M delta) + (if isSuperDeltaOverlap M delta d1 d2 then 1 else 0)) ∧
    -- (3) Exact Rule-by-Rule Step Accounting across ALL 25 active pairs:
    --     (a) `Era` (all 9 pairs) & `LAppPush` (all 3 pairs): UNCONDITIONALLY `+0` (`stepSuperDelta = 0`)!
    --     (b) `DupComm`: socket splicing is UNCONDITIONALLY `+0`, isolated to `wb ∘ w⁻¹` & `wa ∘ w` (`≤ +1`)!
    --     (c) ALL 14 rule classes / 25 tag pairs: `netMaxDDMul net' ≤ netMaxDDMul net + ls10StepSuperDelta`!
    (∀ (net net' : LS10Net SymDag) (i j : Nat) (rest : List (Nat × Nat)) (dec : LS10Decision),
      MatesWellFormed net.mates →
      (∀ m ∈ net.mates, isSkPort m.1 = false ∧ isSkPort m.2.1 = false) →
      ls10FirePair (symDagOpsWithEval ev) net i j rest = some (net', dec) →
      netMaxDDMul M delta net' ≤ netMaxDDMul M delta net + ls10StepSuperDelta M delta ev net i j ∧
      (dec.ruleClass = .era → netMaxDDMul M delta net' ≤ netMaxDDMul M delta net) ∧
      (dec.ruleClass = .lappPush → netMaxDDMul M delta net' ≤ netMaxDDMul M delta net) ∧
      (dec.ruleClass = .dupComm → netMaxDDMul M delta net' ≤ netMaxDDMul M delta net + 1)) := by
  refine ⟨⟨rfl, rfl, rfl, SymDag.ddMul_invSmart M delta, SymDag.ddMul_liftSmart M delta,
           SymDag.ddMul_compSmart_id_left M delta, SymDag.ddMul_compSmart_id_right M delta⟩,
          SymDag.ddMul_compSmart_exact M delta, ?_⟩
  intro net net' i j rest dec hmwf hsk_in hfire
  let D := netMaxDDMul M delta net
  have hD : netMaxDDMul M delta net ≤ D := Nat.le_refl D
  have hD_iff := (netMaxDDMul_le_iff M delta net D).mp hD
  unfold ls10FirePair at hfire
  unfold ls10StepSuperDelta
  cases hni : ls10LookupNode net.nodes i with
  | none => rw [hni] at hfire; cases hfire
  | some ni =>
    cases hnj : ls10LookupNode net.nodes j with
    | none => rw [hni, hnj] at hfire; cases hfire
    | some nj =>
      cases hmate : ls10LookupMate net.mates (.nd i, 0) with
      | none => rw [hni, hnj, hmate] at hfire; cases hfire
      | some mw =>
        rcases mw with ⟨mp, w⟩
        rw [hni, hnj, hmate] at hfire
        dsimp only at hfire ⊢
        have hwa_dd : ni.wire.ddMul M delta ≤ D := hD_iff.1 ni (mem_of_lookupNode hni)
        have hwb_dd : nj.wire.ddMul M delta ≤ D := hD_iff.1 nj (mem_of_lookupNode hnj)
        have hw_dd : w.ddMul M delta ≤ D := hD_iff.2 ((.nd i, 0), mp, w) (mem_of_lookupMate hmate)
        generalize hp1 : ls10LiftAux i j i ni.tag (net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))) [] = res1 at hfire ⊢
        rcases res1 with ⟨mates1, arcs1⟩
        generalize hp2 : ls10LiftAux i j j nj.tag mates1 arcs1 = res2 at hfire ⊢
        rcases res2 with ⟨mates2, arcs⟩
        have harcs_props :
            (∀ e ∈ arcs, isSkPort e.1 = true) ∧
            (∀ e ∈ arcs, e.2.2.ddMul M delta ≤ D) ∧
            (∀ m ∈ mates2, m.2.2.ddMul M delta ≤ D) ∧
            SocketDisjointArcs arcs := by
          have hsub_one : ∀ {x k : Nat} {ms as ms' as' : List (LS10Arc SymDag)}, ls10LiftAuxOne i j x k ms as = (ms', as') →
              (∀ m ∈ ms', m ∈ ms) ∧ (∀ e ∈ as', e ∈ as ∨ ∃ m ∈ ms, e.2.2 = m.2.2) := by
            intro x k ms as ms' as' h1
            dsimp only [ls10LiftAuxOne] at h1
            cases hl : ls10LookupMate ms (.nd x, k) with
            | none =>
              rw [hl] at h1; injection h1 with hm' ha'; subst hm'; subst ha'
              exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
            | some p =>
              rw [hl] at h1; injection h1 with hm' ha'; subst hm'; subst ha'
              exact ⟨fun m hm => (List.mem_filter.mp hm).1, fun e he => by
                rcases List.mem_cons.mp he with rfl | ho
                · exact Or.inr ⟨_, mem_of_lookupMate hl, rfl⟩
                · exact Or.inl ho⟩
          have hsub_aux : ∀ {x : Nat} {tg : LS10Tag} {ms as ms' as' : List (LS10Arc SymDag)}, ls10LiftAux i j x tg ms as = (ms', as') →
              (∀ m ∈ ms', m ∈ ms) ∧ (∀ e ∈ as', e ∈ as ∨ ∃ m ∈ ms, e.2.2 = m.2.2) := by
            intro x tg ms as ms' as' h1
            unfold ls10LiftAux at h1
            cases htag : auxPols tg with
            | nil => rw [htag] at h1; injection h1 with hm' ha'; subst hm'; subst ha'; exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
            | cons _ ps =>
              rw [htag] at h1
              cases ps with
              | nil => exact hsub_one h1
              | cons _ _ =>
                dsimp only at h1
                have ha := hsub_one (rfl : ls10LiftAuxOne i j x 1 ms as = _)
                have hb := hsub_one h1
                refine ⟨fun m hm => ha.1 m (hb.1 m hm), fun e he => ?_⟩
                rcases hb.2 e he with hprev | ⟨m, hm, heq⟩
                · exact ha.2 e hprev
                · exact Or.inr ⟨m, ha.1 m hm, heq⟩
          -- Stronger direct `LiftStateWF` using `net.mates` as the ambient `MatesWellFormed` pool:
          have hl_gen : ∀ (x k : Nat) (hx : x = i ∨ x = j) (ms as : List (LS10Arc SymDag)),
              (∀ m ∈ ms, m ∈ net.mates) →
              SocketDisjointArcs as →
              (∀ e ∈ as, isSkPort e.1 = true ∧
                (∀ x' k', e.1 = (.sk x', k') → ∀ m ∈ ms, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k')) ∧
                (∀ x' k', e.2.1 = (.sk x', k') → ∀ m ∈ ms, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k'))) →
              let res := ls10LiftAuxOne i j x k ms as
              (∀ m ∈ res.1, m ∈ net.mates) ∧
              SocketDisjointArcs res.2 ∧
              (∀ e ∈ res.2, isSkPort e.1 = true ∧
                (∀ x' k', e.1 = (.sk x', k') → ∀ m ∈ res.1, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k')) ∧
                (∀ x' k', e.2.1 = (.sk x', k') → ∀ m ∈ res.1, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k'))) := by
            intro x k _ ms as hsub hdisj hinv
            dsimp only [ls10LiftAuxOne]
            cases hl : ls10LookupMate ms (.nd x, k) with
            | none => exact ⟨hsub, hdisj, hinv⟩
            | some p =>
              rcases p with ⟨yh, v⟩
              dsimp only
              have hm_ms : ((.nd x, k), yh, v) ∈ ms := mem_of_lookupMate hl
              have hm_net : ((.nd x, k), yh, v) ∈ net.mates := hsub _ hm_ms
              let ms' := ms.filter (fun e => e.1 != (.nd x, k) && e.1 != yh)
              let dst : LS10Port :=
                match yh with
                | (.nd yid, yslot) => if yid == i || yid == j then (.sk yid, yslot) else yh
                | _ => yh
              have hsub' : ∀ m ∈ ms', m ∈ net.mates := fun m hm => hsub m (List.mem_filter.mp hm).1
              have hne_pk_yh : (.nd x, k) ≠ yh := hmwf.1 _ hm_net
              have hne_sk_dst : ((.sk x, k) : LS10Port) ≠ dst := by
                intro heq
                cases yh with | mk yk ys =>
                cases yk with
                | root => simp [dst] at heq
                | sk _ => have := (hsk_in _ hm_net).2; simp [isSkPort] at this
                | nd yid =>
                  dsimp only [dst] at heq
                  by_cases hc : (yid == i || yid == j) = true
                  · rw [if_pos hc] at heq; injection heq with h1 h2; injection h1 with hxy; subst hxy; subst h2
                    exact hne_pk_yh rfl
                  · rw [if_neg hc] at heq; cases heq
              have hnot_ms' : ∀ m ∈ ms', m.1 ≠ (.nd x, k) ∧ m.2.1 ≠ (.nd x, k) ∧ m.1 ≠ yh ∧ m.2.1 ≠ yh := by
                intro m hm
                rcases List.mem_filter.mp hm with ⟨hmo, hpred⟩
                have hmn := hsub m hmo
                have h1 : m.1 ≠ (.nd x, k) := by intro h; rw [h] at hpred; simp at hpred
                have h3 : m.1 ≠ yh := by intro h; rw [h] at hpred; simp at hpred
                rcases hmwf.2.2.2 m.1 m.2.1 m.2.2 hmn with ⟨w', hmrev⟩
                rcases hmwf.2.2.2 (.nd x, k) yh v hm_net with ⟨v', hrev_orig⟩
                have h2 : m.2.1 ≠ (.nd x, k) := by
                  intro h; rw [h] at hmrev
                  exact h3 (hmwf.2.1 _ hmrev _ hm_net rfl)
                have h4 : m.2.1 ≠ yh := by
                  intro h; rw [h] at hmrev
                  exact h1 (hmwf.2.1 _ hmrev _ hrev_orig rfl)
                exact ⟨h1, h2, h3, h4⟩
              have hsk_new_not_old : ∀ e ∈ as, e.1 ≠ (.sk x, k) ∧ e.2.1 ≠ (.sk x, k) := by
                intro e he
                rcases hinv e he with ⟨_, h1, h2⟩
                exact ⟨fun h => (h1 x k h _ hm_ms).1 rfl, fun h => (h2 x k h _ hm_ms).1 rfl⟩
              have hdst_sk_not_old : ∀ e ∈ as, isSkPort dst = true → e.1 ≠ dst ∧ e.2.1 ≠ dst := by
                intro e he hskd
                cases yh with | mk yk ys =>
                cases yk with
                | root => simp [dst, isSkPort] at hskd
                | sk _ => have := (hsk_in _ hm_net).2; simp [isSkPort] at this
                | nd yid =>
                  dsimp only [dst] at hskd ⊢
                  by_cases hc : (yid == i || yid == j) = true
                  · rw [if_pos hc]
                    rcases hinv e he with ⟨_, h1, h2⟩
                    exact ⟨fun h => (h1 yid ys h _ hm_ms).2 rfl, fun h => (h2 yid ys h _ hm_ms).2 rfl⟩
                  · rw [if_neg hc] at hskd; simp [isSkPort] at hskd
              have hdisj' : SocketDisjointArcs (((.sk x, k), dst, v) :: as) := by
                refine ⟨fun e he => ?_, fun p q1 w1 q2 w2 h1 h2 hskp => ?_,
                        fun p1 q w1 p2 w2 h1 h2 hskq => ?_, fun p q1 w1 p2 w2 h1 h2 hskp => ?_⟩
                · rcases List.mem_cons.mp he with rfl | ho
                  · exact hne_sk_dst
                  · exact hdisj.1 e ho
                · rcases List.mem_cons.mp h1 with h1a | h1o <;> rcases List.mem_cons.mp h2 with h2a | h2o
                  · injection h1a with _ h1b; injection h1b with h1q _
                    injection h2a with _ h2b; injection h2b with h2q _; rw [h1q, h2q]
                  · injection h1a with h1p _; subst h1p; exact absurd rfl (hsk_new_not_old _ h2o).1
                  · injection h2a with h2p _; subst h2p; exact absurd rfl (hsk_new_not_old _ h1o).1
                  · exact hdisj.2.1 p q1 w1 q2 w2 h1o h2o hskp
                · rcases List.mem_cons.mp h1 with h1a | h1o <;> rcases List.mem_cons.mp h2 with h2a | h2o
                  · injection h1a with h1p _; injection h2a with h2p _; rw [h1p, h2p]
                  · injection h1a with _ h1b; injection h1b with h1q _; subst h1q
                    exact absurd rfl (hdst_sk_not_old _ h2o hskq).2
                  · injection h2a with _ h2b; injection h2b with h2q _; subst h2q
                    exact absurd rfl (hdst_sk_not_old _ h1o hskq).2
                  · exact hdisj.2.2.1 p1 q w1 p2 w2 h1o h2o hskq
                · rcases List.mem_cons.mp h1 with h1a | h1o <;> rcases List.mem_cons.mp h2 with h2a | h2o
                  · injection h1a with h1p _; injection h2a with _ h2b; injection h2b with h2q _
                    rw [h1p] at h2q; exact hne_sk_dst h2q
                  · injection h1a with h1p _; subst h1p; exact (hsk_new_not_old _ h2o).2 rfl
                  · injection h2a with _ h2b; injection h2b with h2q _; subst h2q
                    exact (hdst_sk_not_old _ h1o hskp).1 rfl
                  · exact hdisj.2.2.2 p q1 w1 p2 w2 h1o h2o hskp
              dsimp only [ms'] at hsub'
              refine ⟨hsub', ?_, fun e he => ?_⟩
              · cases yh with | mk yk ys => cases yk <;> exact hdisj'
              rcases List.mem_cons.mp he with rfl | ho
              · refine ⟨rfl, ?_, ?_⟩
                · intro x' k' heq m hm
                  injection heq with h1 h2; injection h1 with hx'; subst hx'; subst h2
                  exact ⟨(hnot_ms' m hm).1, (hnot_ms' m hm).2.1⟩
                · intro x' k' heq m hm
                  cases yh with | mk yk ys =>
                  cases yk with
                  | root => cases heq
                  | sk _ => have := (hsk_in _ hm_net).2; simp [isSkPort] at this
                  | nd yid =>
                    dsimp only [dst] at heq
                    by_cases hc : (yid == i || yid == j) = true
                    · rw [if_pos hc] at heq
                      injection heq with h1 h2; injection h1 with hx'; subst hx'; subst h2
                      exact ⟨(hnot_ms' m hm).2.2.1, (hnot_ms' m hm).2.2.2⟩
                    · rw [if_neg hc] at heq; cases heq
              · rcases hinv e ho with ⟨hsk1, h1, h2⟩
                exact ⟨hsk1, fun x' k' heq m hm => h1 x' k' heq m (List.mem_filter.mp hm).1,
                             fun x' k' heq m hm => h2 x' k' heq m (List.mem_filter.mp hm).1⟩
          have hl_aux : ∀ (x : Nat) (hx : x = i ∨ x = j) (tg : LS10Tag) (ms as : List (LS10Arc SymDag)),
              (∀ m ∈ ms, m ∈ net.mates) → SocketDisjointArcs as →
              (∀ e ∈ as, isSkPort e.1 = true ∧
                (∀ x' k', e.1 = (.sk x', k') → ∀ m ∈ ms, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k')) ∧
                (∀ x' k', e.2.1 = (.sk x', k') → ∀ m ∈ ms, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k'))) →
              let res := ls10LiftAux i j x tg ms as
              (∀ m ∈ res.1, m ∈ net.mates) ∧ SocketDisjointArcs res.2 ∧
              (∀ e ∈ res.2, isSkPort e.1 = true ∧
                (∀ x' k', e.1 = (.sk x', k') → ∀ m ∈ res.1, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k')) ∧
                (∀ x' k', e.2.1 = (.sk x', k') → ∀ m ∈ res.1, m.1 ≠ (.nd x', k') ∧ m.2.1 ≠ (.nd x', k'))) := by
            intro x hx tg ms as hs hd hi; unfold ls10LiftAux
            cases auxPols tg with
            | nil => exact ⟨hs, hd, hi⟩
            | cons _ ps =>
              cases ps with
              | nil => exact hl_gen x 1 hx ms as hs hd hi
              | cons _ _ =>
                dsimp only
                have r1 := hl_gen x 1 hx ms as hs hd hi; dsimp only at r1
                exact hl_gen x 2 hx _ _ r1.1 r1.2.1 r1.2.2
          let mates0 := net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))
          have hsub0 : ∀ m ∈ mates0, m ∈ net.mates := fun m hm => (List.mem_filter.mp hm).1
          have h0d : SocketDisjointArcs ([] : List (LS10Arc SymDag)) :=
            ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h),
             (fun _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
          have hr1 := hl_aux i (Or.inl rfl) ni.tag mates0 [] hsub0 h0d (fun _ h => nomatch h)
          dsimp only at hr1
          rw [hp1] at hr1
          have hr2 := hl_aux j (Or.inr rfl) nj.tag mates1 arcs1 hr1.1 hr1.2.1 hr1.2.2
          dsimp only at hr2
          rw [hp2] at hr2
          have hs1 := hsub_aux hp1
          have hs2 := hsub_aux hp2
          refine ⟨fun e he => (hr2.2.2 e he).1, fun e he => ?_, fun m hm => hD_iff.2 m (hr2.1 m hm), hr2.2.1⟩
          rcases hs2.2 e he with ha1 | ⟨m, hm1, heq⟩
          · rcases hs1.2 e ha1 with hnil | ⟨m, hm0, heq⟩
            · cases hnil
            · rw [heq]; exact hD_iff.2 m (hsub0 m hm0)
          · rw [heq]; exact hD_iff.2 m (hr1.1 m hm1)
        rcases harcs_props with ⟨harcs_sk, harcs_dd, hmates2_dd, harcs_disj⟩
        have hbase_dd : netMaxDDMul M delta ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D := by
          rw [netMaxDDMul_le_iff]
          exact ⟨fun nd hnd => hD_iff.1 nd (List.mem_filter.mp hnd).1, hmates2_dd⟩
        -- Helper: filtering `patchArcs ++ arcs` when every `patchArc` touches a socket and every `arc ∈ arcs` has `isSkPort e.1 = true`
        have hfilt_eq : ∀ (ps : List (LS10Arc SymDag)),
            (∀ e ∈ ps, isSkPort e.1 = true ∨ isSkPort e.2.1 = true) →
            (ps ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1) = ps ++ arcs := by
          intro ps hps
          apply List.filter_eq_self.mpr
          intro e he
          rcases List.mem_append.mp he with hp | ha
          · rcases hps e hp with h1' | h2'
            · simp [h1']
            · simp [h2']
          · simp [harcs_sk e ha]
        -- Case split cleanly over all 12 rule branches!
        by_cases h1 : (ni.tag == .ep || nj.tag == .en) = true
        · -- 1. Era (ALL 9 pairs: UNCONDITIONALLY `+0`!)
          simp only [h1, ↓reduceIte] at hfire ⊢
          injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
          have hfold_era : ∀ (xs : List (LS10Port × Bool)) (nc : Nat) (ns : List (LS10Node SymDag)) (ps : List (LS10Arc SymDag)),
              (∀ p ∈ xs, isSkPort p.1 = true) →
              (∀ nd ∈ ns, nd.wire.ddMul M delta ≤ D) →
              (∀ e ∈ ps, e.2.2 = .id ∧ ((isSkPort e.1 = true ∧ isSkPort e.2.1 = false) ∨ (isSkPort e.1 = false ∧ isSkPort e.2.1 = true))) →
              let r := xs.foldl (fun (acc : Nat × List (LS10Node SymDag) × List (LS10Arc SymDag)) epPair =>
                let (nc, ns, as0) := acc; let (endP, pol) := epPair
                (nc + 1, ⟨nc, if pol then .ep else .en, (symDagOpsWithEval ev).wId⟩ :: ns, (endP, (.nd nc, 0), (symDagOpsWithEval ev).wId) :: as0)) (nc, ns, ps ++ arcs)
              (∀ nd ∈ r.2.1, nd.wire.ddMul M delta ≤ D) ∧
              ∃ ps', r.2.2 = ps' ++ arcs ∧
                ∀ e ∈ ps', e.2.2 = .id ∧ ((isSkPort e.1 = true ∧ isSkPort e.2.1 = false) ∨ (isSkPort e.1 = false ∧ isSkPort e.2.1 = true)) := by
            intro xs; induction xs with
            | nil => intro nc ns ps _ hns hps; exact ⟨hns, ps, rfl, hps⟩
            | cons x xs ih =>
              intro nc ns ps hxs hns hps; rcases x with ⟨endP, pol⟩; simp only [List.foldl_cons]
              have hrec := ih (nc + 1) (⟨nc, if pol then .ep else .en, (symDagOpsWithEval ev).wId⟩ :: ns) ((endP, (.nd nc, 0), (symDagOpsWithEval ev).wId) :: ps)
                (fun p hp => hxs p (List.Mem.tail _ hp))
                (fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { exact Nat.zero_le D }; { exact hns nd ho })
                (fun e he => by
                  rcases List.mem_cons.mp he with rfl | ho
                  · exact ⟨rfl, Or.inl ⟨hxs _ (List.Mem.head _), rfl⟩⟩
                  · exact hps e ho)
              simpa only [List.cons_append] using hrec
          have hxs_sk : ∀ p ∈ List.zip (if ni.tag == .ep then [(.sk j, 1), (.sk j, 2)] else [(.sk i, 1), (.sk i, 2)])
              (if ni.tag == .ep then auxPols nj.tag else auxPols ni.tag), isSkPort p.1 = true := by
            intro p hp
            have hm1 := (List.of_mem_zip hp).1
            cases h : (ni.tag == .ep) <;> simp only [h, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hm1
            · rcases hm1 with h' | h' <;> rw [h'] <;> rfl
            · rcases hm1 with h' | h' <;> rw [h'] <;> rfl
          have he0 := hfold_era _ net.nid (net.nodes.filter (fun nd => nd.id != i && nd.id != j)) []
            hxs_sk (fun nd hnd => hD_iff.1 nd (List.mem_filter.mp hnd).1) (fun _ h => nomatch h)
          simp only [List.nil_append] at he0
          generalize hres : List.foldl _ _ _ = res at he0 ⊢
          rcases res with ⟨niC, nds, acs⟩
          dsimp only at he0
          rcases he0 with ⟨hnds_dd, ps', hps'_eq, hps'_ok⟩
          have hbase' : netMaxDDMul M delta ⟨niC, nds, mates2, rest⟩ ≤ D :=
            (netMaxDDMul_le_iff M delta _ D).mpr ⟨hnds_dd, hmates2_dd⟩
          have hle0 : netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev) ⟨niC, nds, mates2, rest⟩ acs false) ≤ D := by
            rw [hps'_eq]
            apply ls10SpliceArcs_idPatch_ddMul M delta D ev _ _ hbase'
            · intro e he hns1 hns2
              rcases List.mem_append.mp he with hp | ha
              · rw [(hps'_ok e hp).1]; exact Nat.zero_le D
              · rw [harcs_sk e ha] at hns1; cases hns1
            · rw [hfilt_eq ps' (fun e he => by rcases (hps'_ok e he).2 with ⟨h1', _⟩ | ⟨_, h2'⟩ ; { exact Or.inl h1' }; { exact Or.inr h2' })]
              exact idPatchAdj_of_socketDisjoint M delta D ev ps' arcs hps'_ok harcs_dd harcs_disj
          exact ⟨Nat.le_trans hle0 (Nat.le_add_right _ _), (fun _ => hle0), (fun hc => by cases hc), (fun hc => by cases hc)⟩
        · have h1f : (ni.tag == .ep || nj.tag == .en) = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
          by_cases h2 : (ni.tag == .LA && (nj.tag == .A || nj.tag == .FR || nj.tag == .NN)) = true
          · -- 2. LAppPush (ALL 3 pairs: UNCONDITIONALLY `+0`!)
            simp only [h2, ↓reduceIte] at hfire ⊢
            injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
            let an := net.nid; let cn := net.nid + 1
            let bAux : List (LS10Arc SymDag) := match auxPols nj.tag with
              | [] => []
              | [_] => [((.sk j, 1), (.nd cn, 1), .id)]
              | _ :: _ :: _ => [((.sk j, 1), (.nd cn, 1), .id), ((.sk j, 2), (.nd cn, 2), .id)]
            let ps : List (LS10Arc SymDag) := [((.sk i, 1), (.nd an, 1), .id), ((.sk i, 2), (.nd an, 0), .id)] ++ bAux
            have hps_ok : ∀ e ∈ ps, e.2.2 = .id ∧ ((isSkPort e.1 = true ∧ isSkPort e.2.1 = false) ∨ (isSkPort e.1 = false ∧ isSkPort e.2.1 = true)) := by
              intro e he; simp only [ps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with (rfl | rfl) | hb
              · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
              · dsimp only [bAux] at hb
                cases htag : auxPols nj.tag with
                | nil => rw [htag] at hb; cases hb
                | cons _ qs =>
                  rw [htag] at hb
                  cases qs with
                  | nil => simp at hb; subst hb; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                  | cons _ _ => simp at hb; rcases hb with rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            have hbase' : netMaxDDMul M delta ⟨net.nid + 2, ⟨cn, nj.tag, .id⟩ :: ⟨an, .A, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D := by
              rw [netMaxDDMul_le_iff]
              refine ⟨fun nd hnd => ?_, hmates2_dd⟩
              rcases List.mem_cons.mp hnd with rfl | hnd2
              · exact Nat.zero_le D
              · rcases List.mem_cons.mp hnd2 with rfl | hnd3
                · exact Nat.zero_le D
                · exact hD_iff.1 nd (List.mem_filter.mp hnd3).1
            have hfilt_la :
                (([((.sk i, 1), (.nd an, 1), .id), ((.sk i, 2), (.nd an, 0), .id),
                   ((.nd an, 2), (.nd cn, 0), w)] : List (LS10Arc SymDag)) ++ bAux ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1) =
                ps ++ arcs := by
              rw [List.append_assoc, List.filter_append]
              have hrest : (bAux ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1) = bAux ++ arcs := by
                apply List.filter_eq_self.mpr; intro e he
                rcases List.mem_append.mp he with hb | ha
                · dsimp only [bAux] at hb
                  cases htag : auxPols nj.tag with
                  | nil => rw [htag] at hb; cases hb
                  | cons _ qs =>
                    rw [htag] at hb
                    cases qs with
                    | nil => simp at hb; subst hb; rfl
                    | cons _ _ => simp at hb; rcases hb with rfl | rfl <;> rfl
                · simp [harcs_sk e ha]
              rw [hrest]; rfl
            have hle0 : netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev)
                ⟨net.nid + 2, ⟨cn, nj.tag, .id⟩ :: ⟨an, .A, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                (([((.sk i, 1), (.nd an, 1), .id), ((.sk i, 2), (.nd an, 0), .id), ((.nd an, 2), (.nd cn, 0), w)] : List (LS10Arc SymDag)) ++ bAux ++ arcs) false) ≤ D := by
              apply ls10SpliceArcs_idPatch_ddMul M delta D ev _ _ hbase'
              · intro e he hns1 hns2
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with ((rfl | rfl | rfl) | hb) | ha
                · cases hns1
                · cases hns1
                · exact hw_dd
                · have : e ∈ ps := List.mem_append.mpr (Or.inr hb)
                  rw [(hps_ok e this).1]; exact Nat.zero_le D
                · rw [harcs_sk e ha] at hns1; cases hns1
              · rw [hfilt_la]
                exact idPatchAdj_of_socketDisjoint M delta D ev ps arcs hps_ok harcs_dd harcs_disj
            exact ⟨Nat.le_trans hle0 (Nat.le_add_right _ _), (fun hc => by cases hc), (fun _ => hle0), (fun hc => by cases hc)⟩
          · have h2f : (ni.tag == .LA && (nj.tag == .A || nj.tag == .FR || nj.tag == .NN)) = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
            by_cases h3 : (ni.tag == .L && nj.tag == .FR) = true
            · -- 3. LamFrc
              simp only [h3, ↓reduceIte] at hfire ⊢
              injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
              have hbase' : netMaxDDMul M delta ⟨net.nid + 1, ⟨net.nid, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D := by
                rw [netMaxDDMul_le_iff]; refine ⟨fun nd hnd => ?_, hmates2_dd⟩
                rcases List.mem_cons.mp hnd with rfl | ho; { exact Nat.zero_le D }; { exact hD_iff.1 nd (List.mem_filter.mp ho).1 }
              have harcs' : ∀ e ∈ [((.nd net.nid, 0), (.sk j, 1), w), ((.sk i, 1), (.nd net.nid, 1), .id), ((.sk i, 2), (.nd net.nid, 2), .id)] ++ arcs,
                  e.2.2.ddMul M delta ≤ D := by
                intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with (rfl | rfl | rfl) | ha ; { exact hw_dd }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact harcs_dd e ha }
              exact ⟨ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev _ _ false hbase' harcs',
                     (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
            · have h3f : (ni.tag == .L && nj.tag == .FR) = false := Bool.eq_false_iff.mpr h3
              simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
              by_cases h4 : (ni.tag == .NP && nj.tag == .NN) = true
              · -- 4. NfrcAnn
                simp only [h4, ↓reduceIte] at hfire ⊢
                injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                have harcs' : ∀ e ∈ (((.sk i, 1), (.sk j, 1), w) :: arcs), e.2.2.ddMul M delta ≤ D := by
                  intro e he; rcases List.mem_cons.mp he with rfl | ha; { exact hw_dd }; { exact harcs_dd e ha }
                exact ⟨ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev _ _ false hbase_dd harcs',
                       (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
              · have h4f : (ni.tag == .NP && nj.tag == .NN) = false := Bool.eq_false_iff.mpr h4
                simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                by_cases h5 : (ni.tag == .L && nj.tag == .NN) = true
                · -- 5. LamNfrc
                  simp only [h5, ↓reduceIte] at hfire ⊢
                  injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                  have hbase' : netMaxDDMul M delta ⟨net.nid + 3, ⟨net.nid+2, .NN, .id⟩ :: ⟨net.nid+1, .NP, .id⟩ :: ⟨net.nid, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D := by
                    rw [netMaxDDMul_le_iff]; refine ⟨fun nd hnd => ?_, hmates2_dd⟩
                    simp only [List.mem_cons] at hnd
                    rcases hnd with rfl | rfl | rfl | ho ; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact hD_iff.1 nd (List.mem_filter.mp ho).1 }
                  have harcs' : ∀ e ∈ ([((.nd net.nid, 0), (.sk j, 1), w), ((.sk i, 1), (.nd (net.nid+1), 0), .id), ((.sk i, 2), (.nd (net.nid+2), 0), .id),
                      ((.nd (net.nid+1), 1), (.nd net.nid, 1), .id), ((.nd (net.nid+2), 1), (.nd net.nid, 2), .id)] ++ arcs), e.2.2.ddMul M delta ≤ D := by
                    intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with (rfl | rfl | rfl | rfl | rfl) | ha ; { exact hw_dd }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact harcs_dd e ha }
                  exact ⟨ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev _ _ false hbase' harcs',
                         (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                · have h5f : (ni.tag == .L && nj.tag == .NN) = false := Bool.eq_false_iff.mpr h5
                  simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                  by_cases h6 : (ni.tag == .NP && (nj.tag == .A || nj.tag == .FR || nj.tag == .N)) = true
                  · -- 6. NfrcPush
                    simp only [h6, ↓reduceIte] at hfire ⊢
                    injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                    have hfold_np : ∀ (xs : List ((LS10Port × Nat) × Bool)) (nc : Nat) (ns1 ns2 : List (LS10Node SymDag)) (as0 : List (LS10Arc SymDag)),
                        (∀ nd ∈ ns1, nd.wire.ddMul M delta ≤ D) → (∀ e ∈ as0, e.2.2.ddMul M delta ≤ D) →
                        let r1 := xs.foldl (fun (acc : Nat × List (LS10Node SymDag) × List (LS10Arc SymDag)) item =>
                          let (nc, ns, as0) := acc; let ((endP, slot), pol) := item
                          (nc + 1, ⟨nc, if pol then .NP else .NN, (symDagOpsWithEval ev).wId⟩ :: ns,
                           ((.nd nc, 0), endP, (symDagOpsWithEval ev).wId) :: ((.nd net.nid, slot), (.nd nc, 1), (symDagOpsWithEval ev).wId) :: as0)) (nc, ns1, as0)
                        let r2 := xs.foldl (fun (acc : Nat × List (LS10Node SymDag) × List (LS10Arc SymDag)) item =>
                          let (nc, ns, as0) := acc; let ((endP, slot), pol) := item
                          (nc + 1, ⟨nc, if pol then .NP else .NN, .id⟩ :: ns,
                           ((.nd nc, 0), endP, .id) :: ((.nd net.nid, slot), (.nd nc, 1), .id) :: as0)) (nc, ns2, as0)
                        (∀ nd ∈ r1.2.1, nd.wire.ddMul M delta ≤ D) ∧ (∀ e ∈ r1.2.2, e.2.2.ddMul M delta ≤ D) ∧ r1.2.2 = r2.2.2 := by
                      intro xs; induction xs with
                      | nil => intro _ _ _ _ hns has; exact ⟨hns, has, rfl⟩
                      | cons it its ih =>
                        intro nc ns1 ns2 as0 hns has; rcases it with ⟨⟨endP, slot⟩, pol⟩
                        simp only [List.foldl_cons]
                        exact ih (nc + 1) (⟨nc, if pol then .NP else .NN, (symDagOpsWithEval ev).wId⟩ :: ns1) (⟨nc, if pol then .NP else .NN, .id⟩ :: ns2)
                          (((.nd nc, 0), endP, (symDagOpsWithEval ev).wId) :: ((.nd net.nid, slot), (.nd nc, 1), (symDagOpsWithEval ev).wId) :: as0)
                          (fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { exact Nat.zero_le D }; { exact hns nd ho })
                          (fun e he => by rcases List.mem_cons.mp he with rfl | h2'; { exact Nat.zero_le D }; { rcases List.mem_cons.mp h2' with rfl | ho; { exact Nat.zero_le D }; { exact has e ho } })
                    have hnd0_dd : (⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else (symDagOpsWithEval ev).wId⟩ : LS10Node SymDag).wire.ddMul M delta ≤ D := by
                      dsimp only; cases nj.tag == .N ; { exact Nat.zero_le D }; { exact hwb_dd }
                    have hnp := hfold_np (List.zip (List.zip [(.sk j, 1), (.sk j, 2)] [1, 2]) (auxPols nj.tag))
                      (net.nid + 1)
                      (⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else (symDagOpsWithEval ev).wId⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j))
                      [] (((.sk i, 1), (.nd net.nid, 0), w) :: arcs)
                      (fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { exact hnd0_dd }; { exact hD_iff.1 nd (List.mem_filter.mp ho).1 })
                      (fun e he => by rcases List.mem_cons.mp he with rfl | ha; { exact hw_dd }; { exact harcs_dd e ha })
                    dsimp only at hnp
                    rw [← hnp.2.2]
                    generalize hrf : List.foldl _ _ _ = r1 at hnp ⊢
                    rcases r1 with ⟨niC, nds, acs⟩
                    dsimp only at hnp
                    have hbase' : netMaxDDMul M delta ⟨niC, nds, mates2, rest⟩ ≤ D :=
                      (netMaxDDMul_le_iff M delta _ D).mpr ⟨hnp.1, hmates2_dd⟩
                    exact ⟨ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev _ _ false hbase' hnp.2.1,
                           (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                  · have h6f : (ni.tag == .NP && (nj.tag == .A || nj.tag == .FR || nj.tag == .N)) = false := Bool.eq_false_iff.mpr h6
                    simp only [h6f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                    by_cases h7 : (ni.tag == .P && (nj.tag == .FR || nj.tag == .NN)) = true
                    · -- 7. DupDemand
                      simp only [h7, ↓reduceIte] at hfire ⊢
                      injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                      have hbase' : netMaxDDMul M delta ⟨net.nid + 3, ⟨net.nid+2, .P, ni.wire⟩ :: ⟨net.nid+1, nj.tag, .id⟩ :: ⟨net.nid, nj.tag, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D := by
                        rw [netMaxDDMul_le_iff]; refine ⟨fun nd hnd => ?_, hmates2_dd⟩
                        simp only [List.mem_cons] at hnd
                        rcases hnd with rfl | rfl | rfl | ho ; { exact hwa_dd }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact hD_iff.1 nd (List.mem_filter.mp ho).1 }
                      have harcs' : ∀ e ∈ ([((.sk i, 1), (.nd net.nid, 0), .id), ((.sk i, 2), (.nd (net.nid+1), 0), .id),
                          ((.nd (net.nid+2), 0), (.sk j, 1), w), ((.nd net.nid, 1), (.nd (net.nid+2), 1), .id),
                          ((.nd (net.nid+1), 1), (.nd (net.nid+2), 2), .id)] ++ arcs), e.2.2.ddMul M delta ≤ D := by
                        intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with (rfl | rfl | rfl | rfl | rfl) | ha ; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact hw_dd }; { exact Nat.zero_le D }; { exact Nat.zero_le D }; { exact harcs_dd e ha }
                      exact ⟨ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev _ _ false hbase' harcs',
                             (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                    · have h7f : (ni.tag == .P && (nj.tag == .FR || nj.tag == .NN)) = false := Bool.eq_false_iff.mpr h7
                      simp only [h7f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                      by_cases h8 : (ni.tag == .L && nj.tag == .A) = true
                      · -- 8. Beta
                        simp only [h8, ↓reduceIte] at hfire ⊢
                        cases hcmp : DyadPos.cmp ((symDagOpsWithEval ev).wEvalPt w DyadPos.one) DyadPos.one with
                        | gt =>
                          rw [hcmp] at hfire; injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                          have hcmp' : DyadPos.cmp (ev w DyadPos.one) DyadPos.one = .gt := hcmp
                          rw [hcmp']
                          let rHit := if isSuperDeltaOverlap M delta w.liftSmart .xGen then 1 else 0
                          let v := SymDag.compSmart w.liftSmart .xGen
                          have hv_dd : v.ddMul M delta ≤ D + rHit := by
                            dsimp only [v, rHit]; rw [SymDag.ddMul_compSmart_exact, SymDag.ddMul_liftSmart, SymDag.ddMul_xGen]; omega
                          have hbase' : netMaxDDMul M delta ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D + rHit := by omega
                          have harcs' : ∀ e ∈ (((.sk i, 1), (.sk j, 1), v) :: ((.sk i, 2), (.sk j, 2), v) :: arcs), e.2.2.ddMul M delta ≤ D + rHit := by
                            intro e he; simp only [List.mem_cons] at he
                            rcases he with rfl | rfl | ha; { exact hv_dd }; { exact hv_dd }; { have := harcs_dd e ha; omega }
                          have hsp := ls10SpliceArcs_ddMul_le_add_maxSuper M delta (D + rHit) ev _ _ false hbase' harcs'
                          exact ⟨Nat.le_trans hsp (by dsimp only [D, rHit, v]; omega), (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                        | lt =>
                          rw [hcmp] at hfire; injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                          have hcmp' : DyadPos.cmp (ev w DyadPos.one) DyadPos.one = .lt := hcmp
                          rw [hcmp']
                          let rHit := if isSuperDeltaOverlap M delta .xGen w then 1 else 0
                          let v := SymDag.compSmart .xGen w
                          have hv_dd : v.ddMul M delta ≤ D + rHit := by
                            dsimp only [v, rHit]; rw [SymDag.ddMul_compSmart_exact, SymDag.ddMul_xGen]; omega
                          have hbase' : netMaxDDMul M delta ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D + rHit := by omega
                          have harcs' : ∀ e ∈ (((.sk i, 1), (.sk j, 1), v) :: ((.sk i, 2), (.sk j, 2), v) :: arcs), e.2.2.ddMul M delta ≤ D + rHit := by
                            intro e he; simp only [List.mem_cons] at he
                            rcases he with rfl | rfl | ha; { exact hv_dd }; { exact hv_dd }; { have := harcs_dd e ha; omega }
                          have hsp := ls10SpliceArcs_ddMul_le_add_maxSuper M delta (D + rHit) ev _ _ false hbase' harcs'
                          exact ⟨Nat.le_trans hsp (by dsimp only [D, rHit, v]; omega), (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                        | eq =>
                          rw [hcmp] at hfire; injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                          have hcmp' : DyadPos.cmp (ev w DyadPos.one) DyadPos.one = .eq := hcmp
                          rw [hcmp']
                          let rHit := if isSuperDeltaOverlap M delta .xGen w then 1 else 0
                          let v := SymDag.compSmart .xGen w
                          have hv_dd : v.ddMul M delta ≤ D + rHit := by
                            dsimp only [v, rHit]; rw [SymDag.ddMul_compSmart_exact, SymDag.ddMul_xGen]; omega
                          have hbase' : netMaxDDMul M delta ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D + rHit := by omega
                          have harcs' : ∀ e ∈ (((.sk i, 1), (.sk j, 1), v) :: ((.sk i, 2), (.sk j, 2), v) :: arcs), e.2.2.ddMul M delta ≤ D + rHit := by
                            intro e he; simp only [List.mem_cons] at he
                            rcases he with rfl | rfl | ha; { exact hv_dd }; { exact hv_dd }; { have := harcs_dd e ha; omega }
                          have hsp := ls10SpliceArcs_ddMul_le_add_maxSuper M delta (D + rHit) ev _ _ false hbase' harcs'
                          exact ⟨Nat.le_trans hsp (by dsimp only [D, rHit, v]; omega), (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                      · have h8f : (ni.tag == .L && nj.tag == .A) = false := Bool.eq_false_iff.mpr h8
                        simp only [h8f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                        by_cases h9 : (ni.tag == .P && nj.tag == .N) = true
                        · -- 9. DupAnn / DupComm
                          simp only [h9, ↓reduceIte] at hfire ⊢
                          by_cases heq : ((symDagOpsWithEval ev).wEvalPt w ((symDagOpsWithEval ev).wEvalPt ni.wire DyadPos.one) == (symDagOpsWithEval ev).wEvalPt nj.wire DyadPos.one) = true
                          · -- 9A. DupAnn
                            have heq' : (ev w (ev ni.wire DyadPos.one) == ev nj.wire DyadPos.one) = true := heq
                            simp only [heq, ↓reduceIte] at hfire
                            simp only [heq', ↓reduceIte]
                            injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                            have harcs' : ∀ e ∈ (((.sk i, 1), (.sk j, 1), w) :: ((.sk i, 2), (.sk j, 2), w) :: arcs), e.2.2.ddMul M delta ≤ D := by
                              intro e he; simp only [List.mem_cons] at he
                              rcases he with rfl | rfl | ha; { exact hw_dd }; { exact hw_dd }; { exact harcs_dd e ha }
                            exact ⟨ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev _ _ false hbase_dd harcs',
                                   (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                          · -- 9B. DupComm (EXACT isolation: splicing is `+0`, ONLY `wb ∘ w⁻¹` & `wa ∘ w` can add `+1`!)
                            have hneq : ((symDagOpsWithEval ev).wEvalPt w ((symDagOpsWithEval ev).wEvalPt ni.wire DyadPos.one) == (symDagOpsWithEval ev).wEvalPt nj.wire DyadPos.one) = false := Bool.eq_false_iff.mpr heq
                            have hneq' : (ev w (ev ni.wire DyadPos.one) == ev nj.wire DyadPos.one) = false := hneq
                            simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hfire
                            simp only [hneq', Bool.false_eq_true, ↓reduceIte]
                            injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                            let u := SymDag.compSmart nj.wire w.invSmart
                            let v := SymDag.compSmart ni.wire w
                            let rHit := if isSuperDeltaOverlap M delta nj.wire w.invSmart || isSuperDeltaOverlap M delta ni.wire w then 1 else 0
                            have hu_dd : u.ddMul M delta ≤ D + rHit := by
                              dsimp only [u, rHit]; rw [SymDag.ddMul_compSmart_exact, SymDag.ddMul_invSmart]
                              cases isSuperDeltaOverlap M delta nj.wire w.invSmart <;> simp <;> omega
                            have hv_dd : v.ddMul M delta ≤ D + rHit := by
                              dsimp only [v, rHit]; rw [SymDag.ddMul_compSmart_exact]
                              cases isSuperDeltaOverlap M delta ni.wire w <;> simp <;> omega
                            let c0 := net.nid
                            let ps : List (LS10Arc SymDag) :=
                              [((.sk i, 1), (.nd c0, 0), .id), ((.sk i, 2), (.nd (c0+1), 0), .id),
                               ((.nd (c0+2), 0), (.sk j, 1), .id), ((.nd (c0+3), 0), (.sk j, 2), .id)]
                            have hps_ok : ∀ e ∈ ps, e.2.2 = .id ∧ ((isSkPort e.1 = true ∧ isSkPort e.2.1 = false) ∨ (isSkPort e.1 = false ∧ isSkPort e.2.1 = true)) := by
                              intro e he; simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at he
                              rcases he with rfl | rfl | rfl | rfl
                              · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                              · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                              · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                              · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                            have hbase' : netMaxDDMul M delta ⟨c0 + 4, ⟨c0+3, .P, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .N, u⟩ :: ⟨c0, .N, u⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ ≤ D + rHit := by
                              rw [netMaxDDMul_le_iff]; refine ⟨fun nd hnd => ?_, fun m hm => by have := hmates2_dd m hm; omega⟩
                              simp only [List.mem_cons] at hnd
                              rcases hnd with rfl | rfl | rfl | rfl | ho
                              · exact hv_dd
                              · exact hv_dd
                              · exact hu_dd
                              · exact hu_dd
                              · have := hD_iff.1 nd (List.mem_filter.mp ho).1; omega
                            have hfilt_dc :
                                (([((.sk i, 1), (.nd c0, 0), .id), ((.sk i, 2), (.nd (c0+1), 0), .id),
                                   ((.nd (c0+2), 0), (.sk j, 1), .id), ((.nd (c0+3), 0), (.sk j, 2), .id),
                                   ((.nd c0, 1), (.nd (c0+2), 1), w), ((.nd c0, 2), (.nd (c0+3), 1), w),
                                   ((.nd (c0+1), 1), (.nd (c0+2), 2), w), ((.nd (c0+1), 2), (.nd (c0+3), 2), w)] : List (LS10Arc SymDag)) ++ arcs).filter
                                  (fun e => isSkPort e.1 || isSkPort e.2.1) = ps ++ arcs := by
                              rw [List.filter_append]
                              have ha_f : arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1) = arcs :=
                                List.filter_eq_self.mpr (fun e he => by simp [harcs_sk e he])
                              rw [ha_f]; rfl
                            have hle_dc : netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev)
                                ⟨c0 + 4, ⟨c0+3, .P, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .N, u⟩ :: ⟨c0, .N, u⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                ([((.sk i, 1), (.nd c0, 0), .id), ((.sk i, 2), (.nd (c0+1), 0), .id),
                                  ((.nd (c0+2), 0), (.sk j, 1), .id), ((.nd (c0+3), 0), (.sk j, 2), .id),
                                  ((.nd c0, 1), (.nd (c0+2), 1), w), ((.nd c0, 2), (.nd (c0+3), 1), w),
                                  ((.nd (c0+1), 1), (.nd (c0+2), 2), w), ((.nd (c0+1), 2), (.nd (c0+3), 2), w)] ++ arcs) false) ≤ D + rHit := by
                              apply ls10SpliceArcs_idPatch_ddMul M delta (D + rHit) ev _ _ hbase'
                              · intro e he hns1 hns2
                                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                                rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha
                                · cases hns1
                                · cases hns1
                                · cases hns2
                                · cases hns2
                                · dsimp only; omega
                                · dsimp only; omega
                                · dsimp only; omega
                                · dsimp only; omega
                                · rw [harcs_sk e ha] at hns1; cases hns1
                              · rw [hfilt_dc]
                                exact idPatchAdj_of_socketDisjoint M delta (D + rHit) ev ps arcs hps_ok
                                  (fun e he => by have := harcs_dd e he; omega) harcs_disj
                            have hr1 : rHit ≤ 1 := by dsimp only [rHit]; split <;> omega
                            exact ⟨hle_dc, (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => Nat.le_trans hle_dc (by omega))⟩
                        · have h9f : (ni.tag == .P && nj.tag == .N) = false := Bool.eq_false_iff.mpr h9
                          simp only [h9f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                          by_cases h10 : (ni.tag == .P && nj.tag == .A) = true
                          · -- 10. DupApp
                            simp only [h10, ↓reduceIte] at hfire ⊢
                            injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                            let v := SymDag.compSmart ni.wire w
                            let rHit := if isSuperDeltaOverlap M delta ni.wire w then 1 else 0
                            have hv_dd : v.ddMul M delta ≤ D + rHit := by
                              dsimp only [v, rHit]; rw [SymDag.ddMul_compSmart_exact]; omega
                            let c0 := net.nid
                            let acs :=
                              [((.sk i, 1), (.nd c0, 0), w), ((.sk i, 2), (.nd (c0+1), 0), w),
                               ((.nd (c0+2), 0), (.sk j, 1), .id), ((.nd (c0+3), 0), (.sk j, 2), .id),
                               ((.nd c0, 1), (.nd (c0+2), 1), .id), ((.nd c0, 2), (.nd (c0+3), 1), .id),
                               ((.nd (c0+1), 1), (.nd (c0+2), 2), .id), ((.nd (c0+1), 2), (.nd (c0+3), 2), .id)] ++ arcs
                            let sHit := ls10SpliceArcsMaxSuper M delta ev acs false
                            -- Wait: nodes have ddMul ≤ D + rHit, splice produces mates with ddMul ≤ D + sHit!
                            -- Both ≤ D + max rHit sHit!
                            have hbase_only : netMaxDDMul M delta ⟨c0 + 4, [], mates2, rest⟩ ≤ D := by
                              rw [netMaxDDMul_le_iff]; exact ⟨(fun _ h => nomatch h), hmates2_dd⟩
                            have harcs' : ∀ e ∈ acs, e.2.2.ddMul M delta ≤ D := by
                              intro e he; simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                              rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha
                              · exact hw_dd
                              · exact hw_dd
                              · exact Nat.zero_le D
                              · exact Nat.zero_le D
                              · exact Nat.zero_le D
                              · exact Nat.zero_le D
                              · exact Nat.zero_le D
                              · exact Nat.zero_le D
                              · exact harcs_dd e ha
                            have hsp := ls10SpliceArcs_ddMul_le_add_maxSuper M delta D ev
                              ⟨c0 + 4, [], mates2, rest⟩ acs false hbase_only harcs'
                            -- Notice `ls10SpliceArcs` NEVER modifies `nodes` and only uses `nodes` for `todo`!
                            -- Wait: even simpler, run `ls10SpliceArcs_ddMul_le_add_maxSuper` directly on nodes+mates:
                            -- wait `ls10SpliceArcs` leaves `nodes` untouched, so its mates bound is `D + sHit` and nodes bound is `D + rHit`!
                            have hsp_full : netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev)
                                ⟨c0 + 4, ⟨c0+3, .P, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .A, .id⟩ :: ⟨c0, .A, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                acs false) ≤ D + max rHit sHit := by
                              -- Prove a 1-line helper: `ls10SpliceArcs` preserves `nodes` and bounds mates by `D + sHit`!
                              have hbase_m : ∀ (ns : List (LS10Node SymDag)),
                                  (∀ nd ∈ ns, nd.wire.ddMul M delta ≤ D + max rHit sHit) →
                                  netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev) ⟨c0 + 4, ns, mates2, rest⟩ acs false) ≤ D + max rHit sHit := by
                                intro ns hns
                                have hlink2 : ∀ (n : LS10Net SymDag) (a b : LS10Port) (ww : SymDag),
                                    netMaxDDMul M delta n ≤ D + max rHit sHit → ww.ddMul M delta ≤ D + max rHit sHit →
                                    netMaxDDMul M delta (ls10LinkPorts (symDagOpsWithEval ev) n a b ww) ≤ D + max rHit sHit := by
                                  intro n a b ww hn hww; unfold ls10LinkPorts
                                  by_cases hab : (a == b) = true
                                  · simp [hab, hn]
                                  · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
                                    simp only [habf, Bool.false_eq_true, ↓reduceIte]
                                    rw [netMaxDDMul_le_iff] at hn ⊢
                                    refine ⟨hn.1, fun e he => ?_⟩
                                    simp only [List.mem_cons] at he
                                    rcases he with rfl | rfl | hm
                                    · exact hww
                                    · change ww.invSmart.ddMul M delta ≤ _; rw [SymDag.ddMul_invSmart]; exact hww
                                    · exact hn.2 e hm
                                have hfd : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                    netMaxDDMul M delta n ≤ D + max rHit sHit → (∀ e ∈ xs, e.2.2.ddMul M delta ≤ D + max rHit sHit) →
                                    netMaxDDMul M delta (xs.foldl (fun n (a, b, ww) => ls10LinkPorts (symDagOpsWithEval ev) n a b ww) n) ≤ D + max rHit sHit := by
                                  intro xs; induction xs with
                                  | nil => intro n hn _; exact hn
                                  | cons x xs ih =>
                                    intro n hn hall; rcases x with ⟨a, b, ww⟩; simp only [List.foldl_cons]
                                    exact ih _ (hlink2 n a b ww hn (hall _ (List.Mem.head _))) (fun e he => hall e (List.Mem.tail _ he))
                                let sockArcs := acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
                                let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
                                let starts := adj.filter (fun e => !isSkPort e.1)
                                have hadj_dd : ∀ e ∈ adj, e.2.2.ddMul M delta ≤ D := by
                                  intro e he; rw [mem_ls10BuildAdj] at he
                                  rcases he with hm | ⟨a, b, ww, hm, rfl⟩
                                  · exact harcs' e (List.mem_filter.mp hm).1
                                  · dsimp only; rw [SymDag.ddMul_invSmart]; exact harcs' (a, b, ww) (List.mem_filter.mp hm).1
                                have hfsp : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                    netMaxDDMul M delta n ≤ D + max rHit sHit → (∀ st ∈ xs, st ∈ starts) →
                                    netMaxDDMul M delta (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ D + max rHit sHit := by
                                  intro xs; induction xs with
                                  | nil => intro n hn _; exact hn
                                  | cons x xs ih =>
                                    intro n hn hall; simp only [List.foldl_cons]
                                    apply ih _ _ (fun st hs => hall st (List.Mem.tail _ hs))
                                    rcases x with ⟨a, cur0, w0⟩; unfold ls10SpliceStep; dsimp only
                                    cases ls10LookupMate n.mates a with
                                    | some _ => exact hn
                                    | none =>
                                      have hsm := hall _ (List.Mem.head _)
                                      have hw0 := hadj_dd _ (List.mem_filter.mp hsm).1; dsimp only at hw0
                                      have hcnt : ls10SpliceWalkCount M delta (adj.length + 1) adj a cur0 w0 ≤ sHit :=
                                        foldl_max_mem_le (fun st => ls10SpliceWalkCount M delta (adj.length + 1) adj st.1 st.2.1 st.2.2) starts 0 hsm
                                      have hwk := ls10SpliceWalk_ddMul_le_count M delta D ev adj hadj_dd (adj.length + 1) a cur0 w0
                                      exact hlink2 n a _ _ hn (by omega)
                                unfold ls10SpliceArcs; simp only [Bool.false_eq_true, ↓reduceIte]
                                apply hfsp starts _ _ (fun _ h => h)
                                apply hfd _ _ ((netMaxDDMul_le_iff M delta _ _).mpr ⟨hns, fun m hm => by have := hmates2_dd m hm; omega⟩)
                                intro e he; have := harcs' e (List.mem_filter.mp he).1; omega
                              apply hbase_m
                              intro nd hnd; simp only [List.mem_cons] at hnd
                              rcases hnd with rfl | rfl | rfl | rfl | ho
                              · dsimp only; omega
                              · dsimp only; omega
                              · exact Nat.zero_le _
                              · exact Nat.zero_le _
                              · have := hD_iff.1 nd (List.mem_filter.mp ho).1; omega
                            exact ⟨hsp_full, (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                          · have h10f : (ni.tag == .P && nj.tag == .A) = false := Bool.eq_false_iff.mpr h10
                            simp only [h10f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                            by_cases h11 : (ni.tag == .L && nj.tag == .N) = true
                            · -- 11. DupLam
                              simp only [h11, ↓reduceIte] at hfire ⊢
                              injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                              let u := SymDag.compSmart nj.wire w.invSmart
                              let v := SymDag.compSmart .xInv u.liftSmart
                              let rHit := (if isSuperDeltaOverlap M delta nj.wire w.invSmart then 1 else 0) +
                                          (if isSuperDeltaOverlap M delta .xInv u.liftSmart then 1 else 0)
                              have hv_dd : v.ddMul M delta ≤ D + rHit := by
                                dsimp only [v, u, rHit]
                                rw [SymDag.ddMul_compSmart_exact, SymDag.ddMul_xInv, SymDag.ddMul_liftSmart,
                                    SymDag.ddMul_compSmart_exact, SymDag.ddMul_invSmart]
                                omega
                              let c0 := net.nid
                              let acs :=
                                [((.nd c0, 0), (.sk j, 1), w), ((.nd (c0+1), 0), (.sk j, 2), w),
                                 ((.sk i, 1), (.nd (c0+2), 0), .id), ((.sk i, 2), (.nd (c0+3), 0), .id),
                                 ((.nd (c0+2), 1), (.nd c0, 1), .id), ((.nd (c0+2), 2), (.nd (c0+1), 1), .id),
                                 ((.nd (c0+3), 1), (.nd c0, 2), .id), ((.nd (c0+3), 2), (.nd (c0+1), 2), .id)] ++ arcs
                              let sHit := ls10SpliceArcsMaxSuper M delta ev acs false
                              have harcs' : ∀ e ∈ acs, e.2.2.ddMul M delta ≤ D := by
                                intro e he; simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                                rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha
                                · exact hw_dd
                                · exact hw_dd
                                · exact Nat.zero_le D
                                · exact Nat.zero_le D
                                · exact Nat.zero_le D
                                · exact Nat.zero_le D
                                · exact Nat.zero_le D
                                · exact Nat.zero_le D
                                · exact harcs_dd e ha
                              have hsp_full : netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev)
                                  ⟨c0 + 4, ⟨c0+3, .N, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .L, .id⟩ :: ⟨c0, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                  acs false) ≤ D + max rHit sHit := by
                                have hlink2 : ∀ (n : LS10Net SymDag) (a b : LS10Port) (ww : SymDag),
                                    netMaxDDMul M delta n ≤ D + max rHit sHit → ww.ddMul M delta ≤ D + max rHit sHit →
                                    netMaxDDMul M delta (ls10LinkPorts (symDagOpsWithEval ev) n a b ww) ≤ D + max rHit sHit := by
                                  intro n a b ww hn hww; unfold ls10LinkPorts
                                  by_cases hab : (a == b) = true
                                  · simp [hab, hn]
                                  · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
                                    simp only [habf, Bool.false_eq_true, ↓reduceIte]
                                    rw [netMaxDDMul_le_iff] at hn ⊢
                                    refine ⟨hn.1, fun e he => ?_⟩
                                    simp only [List.mem_cons] at he
                                    rcases he with rfl | rfl | hm
                                    · exact hww
                                    · change ww.invSmart.ddMul M delta ≤ _; rw [SymDag.ddMul_invSmart]; exact hww
                                    · exact hn.2 e hm
                                have hfd : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                    netMaxDDMul M delta n ≤ D + max rHit sHit → (∀ e ∈ xs, e.2.2.ddMul M delta ≤ D + max rHit sHit) →
                                    netMaxDDMul M delta (xs.foldl (fun n (a, b, ww) => ls10LinkPorts (symDagOpsWithEval ev) n a b ww) n) ≤ D + max rHit sHit := by
                                  intro xs; induction xs with
                                  | nil => intro n hn _; exact hn
                                  | cons x xs ih =>
                                    intro n hn hall; rcases x with ⟨a, b, ww⟩; simp only [List.foldl_cons]
                                    exact ih _ (hlink2 n a b ww hn (hall _ (List.Mem.head _))) (fun e he => hall e (List.Mem.tail _ he))
                                let sockArcs := acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
                                let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
                                let starts := adj.filter (fun e => !isSkPort e.1)
                                have hadj_dd : ∀ e ∈ adj, e.2.2.ddMul M delta ≤ D := by
                                  intro e he; rw [mem_ls10BuildAdj] at he
                                  rcases he with hm | ⟨a, b, ww, hm, rfl⟩
                                  · exact harcs' e (List.mem_filter.mp hm).1
                                  · dsimp only; rw [SymDag.ddMul_invSmart]; exact harcs' (a, b, ww) (List.mem_filter.mp hm).1
                                have hfsp : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                    netMaxDDMul M delta n ≤ D + max rHit sHit → (∀ st ∈ xs, st ∈ starts) →
                                    netMaxDDMul M delta (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ D + max rHit sHit := by
                                  intro xs; induction xs with
                                  | nil => intro n hn _; exact hn
                                  | cons x xs ih =>
                                    intro n hn hall; simp only [List.foldl_cons]
                                    apply ih _ _ (fun st hs => hall st (List.Mem.tail _ hs))
                                    rcases x with ⟨a, cur0, w0⟩; unfold ls10SpliceStep; dsimp only
                                    cases ls10LookupMate n.mates a with
                                    | some _ => exact hn
                                    | none =>
                                      have hsm := hall _ (List.Mem.head _)
                                      have hw0 := hadj_dd _ (List.mem_filter.mp hsm).1; dsimp only at hw0
                                      have hcnt : ls10SpliceWalkCount M delta (adj.length + 1) adj a cur0 w0 ≤ sHit :=
                                        foldl_max_mem_le (fun st => ls10SpliceWalkCount M delta (adj.length + 1) adj st.1 st.2.1 st.2.2) starts 0 hsm
                                      have hwk := ls10SpliceWalk_ddMul_le_count M delta D ev adj hadj_dd (adj.length + 1) a cur0 w0
                                      exact hlink2 n a _ _ hn (by omega)
                                unfold ls10SpliceArcs; simp only [Bool.false_eq_true, ↓reduceIte]
                                apply hfsp starts _ _ (fun _ h => h)
                                apply hfd _ _ ((netMaxDDMul_le_iff M delta _ _).mpr ⟨fun nd hnd => ?_, fun m hm => by have := hmates2_dd m hm; omega⟩)
                                · intro e he; have := harcs' e (List.mem_filter.mp he).1; omega
                                · simp only [List.mem_cons] at hnd
                                  rcases hnd with rfl | rfl | rfl | rfl | ho
                                  · dsimp only; omega
                                  · dsimp only; omega
                                  · exact Nat.zero_le _
                                  · exact Nat.zero_le _
                                  · have := hD_iff.1 nd (List.mem_filter.mp ho).1; omega
                              exact ⟨hsp_full, (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                            · have h11f : (ni.tag == .L && nj.tag == .N) = false := Bool.eq_false_iff.mpr h11
                              simp only [h11f, Bool.false_eq_true, ↓reduceIte] at hfire ⊢
                              by_cases h12 : (ni.tag == .LA && nj.tag == .N) = true
                              · -- 12. DupLApp
                                simp only [h12, ↓reduceIte] at hfire ⊢
                                injection hfire with hpair; injection hpair with hnet' hdec; subst hnet'; subst hdec
                                let v := SymDag.compSmart nj.wire w.invSmart
                                let rHit := if isSuperDeltaOverlap M delta nj.wire w.invSmart then 1 else 0
                                have hv_dd : v.ddMul M delta ≤ D + rHit := by
                                  dsimp only [v, rHit]; rw [SymDag.ddMul_compSmart_exact, SymDag.ddMul_invSmart]; omega
                                let c0 := net.nid
                                let acs :=
                                  [((.nd c0, 0), (.sk j, 1), w), ((.nd (c0+1), 0), (.sk j, 2), w),
                                   ((.sk i, 1), (.nd (c0+2), 0), .id), ((.sk i, 2), (.nd (c0+3), 0), .id),
                                   ((.nd (c0+2), 1), (.nd c0, 1), .id), ((.nd (c0+2), 2), (.nd (c0+1), 1), .id),
                                   ((.nd (c0+3), 1), (.nd c0, 2), .id), ((.nd (c0+3), 2), (.nd (c0+1), 2), .id)] ++ arcs
                                let sHit := ls10SpliceArcsMaxSuper M delta ev acs false
                                have harcs' : ∀ e ∈ acs, e.2.2.ddMul M delta ≤ D := by
                                  intro e he; simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                                  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha
                                  · exact hw_dd
                                  · exact hw_dd
                                  · exact Nat.zero_le D
                                  · exact Nat.zero_le D
                                  · exact Nat.zero_le D
                                  · exact Nat.zero_le D
                                  · exact Nat.zero_le D
                                  · exact Nat.zero_le D
                                  · exact harcs_dd e ha
                                have hsp_full : netMaxDDMul M delta (ls10SpliceArcs (symDagOpsWithEval ev)
                                    ⟨c0 + 4, ⟨c0+3, .N, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .LA, .id⟩ :: ⟨c0, .LA, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                    acs false) ≤ D + max rHit sHit := by
                                  have hlink2 : ∀ (n : LS10Net SymDag) (a b : LS10Port) (ww : SymDag),
                                      netMaxDDMul M delta n ≤ D + max rHit sHit → ww.ddMul M delta ≤ D + max rHit sHit →
                                      netMaxDDMul M delta (ls10LinkPorts (symDagOpsWithEval ev) n a b ww) ≤ D + max rHit sHit := by
                                    intro n a b ww hn hww; unfold ls10LinkPorts
                                    by_cases hab : (a == b) = true
                                    · simp [hab, hn]
                                    · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
                                      simp only [habf, Bool.false_eq_true, ↓reduceIte]
                                      rw [netMaxDDMul_le_iff] at hn ⊢
                                      refine ⟨hn.1, fun e he => ?_⟩
                                      simp only [List.mem_cons] at he
                                      rcases he with rfl | rfl | hm
                                      · exact hww
                                      · change ww.invSmart.ddMul M delta ≤ _; rw [SymDag.ddMul_invSmart]; exact hww
                                      · exact hn.2 e hm
                                  have hfd : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                      netMaxDDMul M delta n ≤ D + max rHit sHit → (∀ e ∈ xs, e.2.2.ddMul M delta ≤ D + max rHit sHit) →
                                      netMaxDDMul M delta (xs.foldl (fun n (a, b, ww) => ls10LinkPorts (symDagOpsWithEval ev) n a b ww) n) ≤ D + max rHit sHit := by
                                    intro xs; induction xs with
                                    | nil => intro n hn _; exact hn
                                    | cons x xs ih =>
                                      intro n hn hall; rcases x with ⟨a, b, ww⟩; simp only [List.foldl_cons]
                                      exact ih _ (hlink2 n a b ww hn (hall _ (List.Mem.head _))) (fun e he => hall e (List.Mem.tail _ he))
                                  let sockArcs := acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
                                  let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
                                  let starts := adj.filter (fun e => !isSkPort e.1)
                                  have hadj_dd : ∀ e ∈ adj, e.2.2.ddMul M delta ≤ D := by
                                    intro e he; rw [mem_ls10BuildAdj] at he
                                    rcases he with hm | ⟨a, b, ww, hm, rfl⟩
                                    · exact harcs' e (List.mem_filter.mp hm).1
                                    · dsimp only; rw [SymDag.ddMul_invSmart]; exact harcs' (a, b, ww) (List.mem_filter.mp hm).1
                                  have hfsp : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                      netMaxDDMul M delta n ≤ D + max rHit sHit → (∀ st ∈ xs, st ∈ starts) →
                                      netMaxDDMul M delta (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ D + max rHit sHit := by
                                    intro xs; induction xs with
                                    | nil => intro n hn _; exact hn
                                    | cons x xs ih =>
                                      intro n hn hall; simp only [List.foldl_cons]
                                      apply ih _ _ (fun st hs => hall st (List.Mem.tail _ hs))
                                      rcases x with ⟨a, cur0, w0⟩; unfold ls10SpliceStep; dsimp only
                                      cases ls10LookupMate n.mates a with
                                      | some _ => exact hn
                                      | none =>
                                        have hsm := hall _ (List.Mem.head _)
                                        have hw0 := hadj_dd _ (List.mem_filter.mp hsm).1; dsimp only at hw0
                                        have hcnt : ls10SpliceWalkCount M delta (adj.length + 1) adj a cur0 w0 ≤ sHit :=
                                          foldl_max_mem_le (fun st => ls10SpliceWalkCount M delta (adj.length + 1) adj st.1 st.2.1 st.2.2) starts 0 hsm
                                        have hwk := ls10SpliceWalk_ddMul_le_count M delta D ev adj hadj_dd (adj.length + 1) a cur0 w0
                                        exact hlink2 n a _ _ hn (by omega)
                                  unfold ls10SpliceArcs; simp only [Bool.false_eq_true, ↓reduceIte]
                                  apply hfsp starts _ _ (fun _ h => h)
                                  apply hfd _ _ ((netMaxDDMul_le_iff M delta _ _).mpr ⟨fun nd hnd => ?_, fun m hm => by have := hmates2_dd m hm; omega⟩)
                                  · intro e he; have := harcs' e (List.mem_filter.mp he).1; omega
                                  · simp only [List.mem_cons] at hnd
                                    rcases hnd with rfl | rfl | rfl | rfl | ho
                                    · dsimp only; omega
                                    · dsimp only; omega
                                    · exact Nat.zero_le _
                                    · exact Nat.zero_le _
                                    · have := hD_iff.1 nd (List.mem_filter.mp ho).1; omega
                                exact ⟨hsp_full, (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩
                              · have h12f : (ni.tag == .LA && nj.tag == .N) = false := Bool.eq_false_iff.mpr h12
                                simp only [h12f, Bool.false_eq_true, ↓reduceIte] at hfire; cases hfire

-- =============================================================================
-- 5C. Unconditional Linear `SymDag` Height & Base-Atom Trace Bounds
--     (ZERO `Classical.choice`: `[propext, Quot.sound]` ONLY!)
-- =============================================================================

theorem ls10SpliceWalk_height_and_atoms (ev : SymDag → DyadPos → DyadPos) (H : Nat)
    (adj : List (LS10Arc SymDag))
    (hadj_h : ∀ e ∈ adj, e.2.2.height ≤ H)
    (hadj_b : ∀ e ∈ adj, e.2.2.allBaseAtoms) :
    ∀ (fuel : Nat) (prev cur : LS10Port) (w : SymDag),
      w.allBaseAtoms →
      let res := ls10SpliceWalk (symDagOpsWithEval ev) fuel adj prev cur w
      res.2.height ≤ max H w.height + fuel ∧ res.2.allBaseAtoms := by
  intro fuel; induction fuel with
  | zero => intro _ _ w hb; simp [ls10SpliceWalk]; exact ⟨by omega, hb⟩
  | succ fuel ih =>
    intro prev cur w hb
    unfold ls10SpliceWalk
    by_cases hsk : (!isSkPort cur) = true
    · simp only [hsk, ↓reduceIte]; exact ⟨by omega, hb⟩
    · have hskf : (!isSkPort cur) = false := Bool.eq_false_iff.mpr hsk
      simp only [hskf, Bool.false_eq_true, ↓reduceIte]
      cases hf : adj.find? (fun e => e.1 == cur && e.2.1 != prev) with
      | none => dsimp only; exact ⟨by omega, hb⟩
      | some e' =>
        rcases mem_of_find?_some hf with ⟨he'mem, _⟩
        rcases e' with ⟨e1, dst, v⟩
        have hrec := ih cur dst (SymDag.compSmart w v) (SymDag.allBaseAtoms_compSmart hb (hadj_b (e1, dst, v) he'mem))
        have hch := SymDag.height_compSmart w v
        have heh := hadj_h (e1, dst, v) he'mem
        dsimp only [symDagOpsWithEval] at hrec heh ⊢
        exact ⟨by omega, hrec.2⟩

theorem ls10SpliceArcs_height_and_atoms (ev : SymDag → DyadPos → DyadPos) (H : Nat)
    (net : LS10Net SymDag) (arcs : List (LS10Arc SymDag)) (cm : Bool)
    (hnet_h : netMaxHeight net ≤ H) (hnet_b : netAllBaseAtoms net)
    (harcs_h : ∀ e ∈ arcs, e.2.2.height ≤ H) (harcs_b : ∀ e ∈ arcs, e.2.2.allBaseAtoms) :
    let sockArcs := if cm then arcs else arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
    let out := ls10SpliceArcs (symDagOpsWithEval ev) net arcs cm
    netMaxHeight out ≤ H + 2 * sockArcs.length + 3 ∧ netAllBaseAtoms out := by
  let sockArcs := if cm then arcs else arcs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)
  let B := H + 2 * sockArcs.length + 3
  have hlink : ∀ (n : LS10Net SymDag) (a b : LS10Port) (w : SymDag),
      netMaxHeight n ≤ B → netAllBaseAtoms n → w.height + 1 ≤ B → w.allBaseAtoms →
      netMaxHeight (ls10LinkPorts (symDagOpsWithEval ev) n a b w) ≤ B ∧
      netAllBaseAtoms (ls10LinkPorts (symDagOpsWithEval ev) n a b w) := by
    intro n a b w hn hb hw hwb
    unfold ls10LinkPorts
    by_cases hab : (a == b) = true
    · simp [hab]; exact ⟨hn, hb⟩
    · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
      simp only [habf, Bool.false_eq_true, ↓reduceIte]
      rw [netMaxHeight_le_iff] at hn ⊢
      refine ⟨⟨hn.1, fun e he => ?_⟩, ⟨hb.1, fun e he => ?_⟩⟩
      · simp only [List.mem_cons] at he
        rcases he with rfl | rfl | hm
        · dsimp only; omega
        · dsimp only [symDagOpsWithEval]; have := SymDag.height_invSmart w; omega
        · exact hn.2 e hm
      · simp only [List.mem_cons] at he
        rcases he with rfl | rfl | hm
        · exact hwb
        · exact SymDag.allBaseAtoms_invSmart hwb
        · exact hb.2 e hm
  have hfd : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
      netMaxHeight n ≤ B → netAllBaseAtoms n →
      (∀ e ∈ xs, e.2.2.height + 1 ≤ B ∧ e.2.2.allBaseAtoms) →
      netMaxHeight (xs.foldl (fun n (a, b, w) => ls10LinkPorts (symDagOpsWithEval ev) n a b w) n) ≤ B ∧
      netAllBaseAtoms (xs.foldl (fun n (a, b, w) => ls10LinkPorts (symDagOpsWithEval ev) n a b w) n) := by
    intro xs; induction xs with
    | nil => intro n hn hb _; exact ⟨hn, hb⟩
    | cons x xs ih =>
      intro n hn hb hall; rcases x with ⟨a, b, w⟩; simp only [List.foldl_cons]
      have h1 := hlink n a b w hn hb (hall _ (List.Mem.head _)).1 (hall _ (List.Mem.head _)).2
      exact ih _ h1.1 h1.2 (fun e he => hall e (List.Mem.tail _ he))
  let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
  have hadj_len : adj.length = 2 * sockArcs.length := length_ls10BuildAdj _ sockArcs
  have hadj_props : ∀ e ∈ adj, e.2.2.height ≤ H + 1 ∧ e.2.2.allBaseAtoms := by
    intro e he; rw [mem_ls10BuildAdj] at he
    have hs : ∀ x ∈ sockArcs, x.2.2.height ≤ H ∧ x.2.2.allBaseAtoms := by
      intro x hx; cases cm with
      | true => exact ⟨harcs_h x hx, harcs_b x hx⟩
      | false => exact ⟨harcs_h x (List.mem_filter.mp hx).1, harcs_b x (List.mem_filter.mp hx).1⟩
    rcases he with hm | ⟨a, b, w, hm, rfl⟩
    · have h1 := hs e hm; exact ⟨by omega, h1.2⟩
    · have h1 := hs (a, b, w) hm; have h2 := SymDag.height_invSmart w
      dsimp only at h1 ⊢
      exact ⟨by omega, SymDag.allBaseAtoms_invSmart h1.2⟩
  have hfsp : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
      netMaxHeight n ≤ B → netAllBaseAtoms n → (∀ st ∈ xs, st ∈ adj) →
      netMaxHeight (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ B ∧
      netAllBaseAtoms (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) := by
    intro xs; induction xs with
    | nil => intro n hn hb _; exact ⟨hn, hb⟩
    | cons x xs ih =>
      intro n hn hb hall; simp only [List.foldl_cons]
      have h1 : netMaxHeight (ls10SpliceStep (symDagOpsWithEval ev) adj n x) ≤ B ∧
                netAllBaseAtoms (ls10SpliceStep (symDagOpsWithEval ev) adj n x) := by
        rcases x with ⟨a, cur0, w0⟩; unfold ls10SpliceStep; dsimp only
        cases ls10LookupMate n.mates a with
        | some _ => exact ⟨hn, hb⟩
        | none =>
          dsimp only
          have hst := hadj_props _ (hall _ (List.Mem.head _))
          have hwk := ls10SpliceWalk_height_and_atoms ev (H + 1) adj (fun e he => (hadj_props e he).1)
            (fun e he => (hadj_props e he).2) (adj.length + 1) a cur0 w0 hst.2
          have hst1 := hst.1; have hwk1 := hwk.1
          dsimp only at hst1 hwk1
          exact hlink n a _ _ hn hb (by dsimp only [B]; omega) hwk.2
      exact ih _ h1.1 h1.2 (fun st hs => hall st (List.Mem.tail _ hs))
  unfold ls10SpliceArcs
  cases cm with
  | true =>
    simp only [↓reduceIte, List.foldl_nil]
    exact hfsp _ net (by dsimp only [B]; omega) hnet_b (fun st hs => (List.mem_filter.mp hs).1)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hd := hfd (arcs.filter (fun e => !isSkPort e.1 && !isSkPort e.2.1)) net (by dsimp only [B]; omega) hnet_b
      (fun e he => ⟨by have := harcs_h e (List.mem_filter.mp he).1; dsimp only [B]; omega, harcs_b e (List.mem_filter.mp he).1⟩)
    exact hfsp _ _ hd.1 hd.2 (fun st hs => (List.mem_filter.mp hs).1)

private theorem wireShift_baseAtoms (ev : SymDag → DyadPos → DyadPos) (k : Nat) :
    (wireShift (symDagOpsWithEval ev) k).allBaseAtoms := by
  induction k with
  | zero => trivial
  | succ k ih => exact SymDag.allBaseAtoms_compSmart ih trivial

private theorem ls10CompileRawGo_baseAtoms (ev : SymDag → DyadPos → DyadPos) (t : UTTerm) :
    ∀ nid fresh nodes arcs,
      (∀ nd ∈ nodes, nd.wire.allBaseAtoms) → (∀ e ∈ arcs, e.2.2.allBaseAtoms) →
      let r := ls10CompileRawGo (symDagOpsWithEval ev) t nid fresh nodes arcs
      (∀ nd ∈ r.2.2.2.2.1, nd.wire.allBaseAtoms) ∧ (∀ e ∈ r.2.2.2.2.2, e.2.2.allBaseAtoms) := by
  induction t with
  | var _ => intro _ _ _ _ hn ha; exact ⟨hn, ha⟩
  | lam b ih =>
    intro nid fresh nodes arcs hn ha
    dsimp only [ls10CompileRawGo]
    have hr := ih nid fresh nodes arcs hn ha
    generalize ls10CompileRawGo (symDagOpsWithEval ev) b nid fresh nodes arcs = rb at hr ⊢
    rcases rb with ⟨bp, vs, nid1, fresh1, nodes1, arcs1⟩
    cases vs.find? (fun e => e.1 == 0) with
    | none =>
      refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
      · simp only [List.mem_cons] at hnd; rcases hnd with rfl | rfl | ho ; { trivial }; { trivial }; { exact hr.1 nd ho }
      · simp only [List.mem_cons] at he; rcases he with rfl | rfl | ho ; { trivial }; { trivial }; { exact hr.2 e ho }
    | some e =>
      rcases e with ⟨_, vp, k⟩
      refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
      · simp only [List.mem_cons] at hnd; rcases hnd with rfl | ho ; { trivial }; { exact hr.1 nd ho }
      · simp only [List.mem_cons] at he
        rcases he with rfl | rfl | ho ; { exact wireShift_baseAtoms ev k }; { trivial }; { exact hr.2 e ho }
  | app f a ihf iha =>
    intro nid fresh nodes arcs hn ha
    dsimp only [ls10CompileRawGo]
    have hrf := ihf nid fresh nodes arcs hn ha
    generalize ls10CompileRawGo (symDagOpsWithEval ev) f nid fresh nodes arcs = rf at hrf ⊢
    rcases rf with ⟨fp, vf, nid1, fresh1, nodes1, arcs1⟩
    have hra := iha nid1 fresh1 nodes1 arcs1 hrf.1 hrf.2
    generalize ls10CompileRawGo (symDagOpsWithEval ev) a nid1 fresh1 nodes1 arcs1 = ra at hra ⊢
    rcases ra with ⟨ap, va, nid2, fresh2, nodes2, arcs2⟩
    have hfold : ∀ (xs : List (Nat × LS10Port × Nat)) (vsAcc : List (Nat × LS10Port × Nat))
        (nc : Nat) (ns : List (LS10Node SymDag)) (as0 : List (LS10Arc SymDag)),
        (∀ nd ∈ ns, nd.wire.allBaseAtoms) → (∀ e ∈ as0, e.2.2.allBaseAtoms) →
        let r := xs.foldl (fun acc e =>
          let (vsA, nc, ns, as0) := acc; let (j, p, k) := e
          match vf.find? (fun ef => ef.1 == j) with
          | some (_, q, h) =>
            ((j, (.nd nc, 0), 0) :: vsA, nc + 1, ⟨nc, .N, wireShift (symDagOpsWithEval ev) j⟩ :: ns,
             ((.nd nc, 1), q, wireShift (symDagOpsWithEval ev) h) :: ((.nd nc, 2), p, wireShift (symDagOpsWithEval ev) k) :: as0)
          | none => ((j, p, k) :: vsA, nc, ns, as0)) (vsAcc, nc, ns, as0)
        (∀ nd ∈ r.2.2.1, nd.wire.allBaseAtoms) ∧ (∀ e ∈ r.2.2.2, e.2.2.allBaseAtoms) := by
      intro xs; induction xs with
      | nil => intro _ _ _ _ hns has; exact ⟨hns, has⟩
      | cons e es ihe =>
        intro vsAcc nc ns as0 hns has; rcases e with ⟨j, p, k⟩; simp only [List.foldl_cons]
        cases vf.find? (fun ef => ef.1 == j) with
        | none => exact ihe _ _ _ _ hns has
        | some ef =>
          rcases ef with ⟨_, q, h⟩
          exact ihe _ _ _ _
            (fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { exact wireShift_baseAtoms ev j }; { exact hns nd ho })
            (fun e he => by
              simp only [List.mem_cons] at he
              rcases he with rfl | rfl | ho ; { exact wireShift_baseAtoms ev h }; { exact wireShift_baseAtoms ev k }; { exact has e ho })
    exact hfold va _ (nid2 + 1) (⟨nid2, .A, .id⟩ :: nodes2)
      (((.nd nid2, 0), fp, .id) :: ((.nd nid2, 1), ap, .id) :: arcs2)
      (fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { trivial }; { exact hra.1 nd ho })
      (fun e he => by simp only [List.mem_cons] at he; rcases he with rfl | rfl | ho ; { trivial }; { trivial }; { exact hra.2 e ho })

private theorem liftAux_length_and_props {W : Type} (i j : Nat) (ta tb : LS10Tag) (mates : List (LS10Arc W)) :
    let (m1, a1) := ls10LiftAux i j i ta mates []
    let (m2, a2) := ls10LiftAux i j j tb m1 a1
    a2.length ≤ 4 ∧ (∀ e ∈ a2, ∃ m ∈ mates, e.2.2 = m.2.2) ∧ (∀ m ∈ m2, m ∈ mates) := by
  have hone : ∀ {x k : Nat} {ms as : List (LS10Arc W)},
      let res := ls10LiftAuxOne i j x k ms as
      res.2.length ≤ as.length + 1 ∧ (∀ m ∈ res.1, m ∈ ms) ∧ (∀ e ∈ res.2, e ∈ as ∨ ∃ m ∈ ms, e.2.2 = m.2.2) := by
    intro x k ms as; dsimp only [ls10LiftAuxOne]
    cases hl : ls10LookupMate ms (.nd x, k) with
    | none => dsimp only; exact ⟨by omega, fun _ h => h, fun _ h => Or.inl h⟩
    | some p =>
      dsimp only
      exact ⟨by simp, fun m hm => (List.mem_filter.mp hm).1, fun e he => by
        rcases List.mem_cons.mp he with rfl | ho
        · exact Or.inr ⟨_, mem_of_lookupMate hl, rfl⟩
        · exact Or.inl ho⟩
  have haux : ∀ {x : Nat} {tg : LS10Tag} {ms as : List (LS10Arc W)},
      let res := ls10LiftAux i j x tg ms as
      res.2.length ≤ as.length + 2 ∧ (∀ m ∈ res.1, m ∈ ms) ∧ (∀ e ∈ res.2, e ∈ as ∨ ∃ m ∈ ms, e.2.2 = m.2.2) := by
    intro x tg ms as; dsimp only [ls10LiftAux]
    cases auxPols tg with
    | nil => dsimp only; exact ⟨by omega, fun _ h => h, fun _ h => Or.inl h⟩
    | cons _ ps =>
      cases ps with
      | nil =>
        have h1 := hone (x := x) (k := 1) (ms := ms) (as := as)
        dsimp only at h1 ⊢; exact ⟨by omega, h1.2.1, h1.2.2⟩
      | cons _ _ =>
        dsimp only
        have h1 := hone (x := x) (k := 1) (ms := ms) (as := as); dsimp only at h1
        have h2 := hone (x := x) (k := 2) (ms := (ls10LiftAuxOne i j x 1 ms as).1) (as := (ls10LiftAuxOne i j x 1 ms as).2)
        dsimp only at h2
        refine ⟨by omega, fun m hm => h1.2.1 m (h2.2.1 m hm), fun e he => ?_⟩
        rcases h2.2.2 e he with hp | ⟨m, hm, heq⟩
        · exact h1.2.2 e hp
        · exact Or.inr ⟨m, h1.2.1 m hm, heq⟩
  have r1 := haux (x := i) (tg := ta) (ms := mates) (as := []); dsimp only at r1
  generalize hp1 : ls10LiftAux i j i ta mates [] = res1 at r1 ⊢
  rcases res1 with ⟨m1, a1⟩
  dsimp only at r1 ⊢
  have r2 := haux (x := j) (tg := tb) (ms := m1) (as := a1); dsimp only at r2
  generalize hp2 : ls10LiftAux i j j tb m1 a1 = res2 at r2 ⊢
  rcases res2 with ⟨m2, a2⟩
  dsimp only at r2 ⊢
  refine ⟨by simp at r1; omega, fun e he => ?_, fun m hm => r1.2.1 m (r2.2.1 m hm)⟩
  rcases r2.2.2 e he with ha1 | ⟨m, hm, heq⟩
  · rcases r1.2.2 e ha1 with hnil | ⟨m, hm, heq⟩
    · cases hnil
    · exact ⟨m, hm, heq⟩
  · exact ⟨m, r1.2.1 m hm, heq⟩

private theorem filter_length_le_add {α : Type} (p : α → Bool) (xs ys : List α) :
    ((xs ++ ys).filter p).length ≤ (xs.filter p).length + ys.length := by
  rw [List.filter_append, List.length_append]
  have := List.length_filter_le p ys
  omega

/-- Headline Theorem 4 (`theorem_ls10_trace_height_and_atoms_bound`):
    100% Constructive Zero-`Classical.choice` (`[propext, Quot.sound]` only!) Trace Invariants:
    (1) Every compiled term satisfies `netAllBaseAtoms`;
    (2) Every single `LS10` step preserves `netAllBaseAtoms` and grows `netMaxHeight` by AT MOST `+22`;
    (3) Every `u`-step `LS10` trace preserves `netAllBaseAtoms` and satisfies
        `netMaxHeight net_u ≤ netMaxHeight net0 + 22 * u`! -/
theorem theorem_ls10_trace_height_and_atoms_bound (ev : SymDag → DyadPos → DyadPos) :
    (∀ (t : UTTerm) (withNfrc : Bool),
      netAllBaseAtoms (ls10CompileNet (symDagOpsWithEval ev) t withNfrc)) ∧
    (∀ (net net' : LS10Net SymDag) (dec : LS10Decision),
      netAllBaseAtoms net →
      ls10Step (symDagOpsWithEval ev) net = some (net', dec) →
      netMaxHeight net' ≤ netMaxHeight net + 22 ∧ netAllBaseAtoms net') ∧
    (∀ (u : Nat) (net0 netU : LS10Net SymDag) (decs : List LS10Decision),
      netAllBaseAtoms net0 →
      ls10Run (symDagOpsWithEval ev) u net0 = some (netU, decs) →
      netMaxHeight netU ≤ netMaxHeight net0 + 22 * u ∧ netAllBaseAtoms netU) := by
  have hcomp_b : ∀ (t : UTTerm) (withNfrc : Bool),
      netAllBaseAtoms (ls10CompileNet (symDagOpsWithEval ev) t withNfrc) := by
    intro t withNfrc; unfold ls10CompileNet
    have hraw := ls10CompileRawGo_baseAtoms ev t 0 0 [] [] (fun _ h => nomatch h) (fun _ h => nomatch h)
    generalize ls10CompileRawGo (symDagOpsWithEval ev) t 0 0 [] [] = r0 at hraw ⊢
    rcases r0 with ⟨rp, _, nid, _, nodes, arcs⟩
    cases withNfrc with
    | true =>
      dsimp only
      let H0 := max (nodesMaxHeight (⟨nid, .NN, .id⟩ :: nodes)) (arcsMaxHeight (((.root, 0), (.nd nid, 1), .id) :: ((.nd nid, 0), rp, .id) :: arcs))
      have hsp := ls10SpliceArcs_height_and_atoms ev H0 ⟨nid + 1, ⟨nid, .NN, .id⟩ :: nodes, [], []⟩
        (((.root, 0), (.nd nid, 1), .id) :: ((.nd nid, 0), rp, .id) :: arcs) true
        (by rw [netMaxHeight_le_iff]; exact ⟨fun nd hnd => Nat.le_trans (foldl_max_mem_le (fun nd : LS10Node SymDag => nd.wire.height) _ 0 hnd) (Nat.le_max_left _ _), fun _ h => nomatch h⟩)
        ⟨fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { trivial }; { exact hraw.1 nd ho }, fun _ h => nomatch h⟩
        (fun e he => Nat.le_trans (foldl_max_mem_le (fun e : LS10Arc SymDag => e.2.2.height) _ 0 he) (Nat.le_max_right _ _))
        (fun e he => by simp only [List.mem_cons] at he; rcases he with rfl | rfl | ho ; { trivial }; { trivial }; { exact hraw.2 e ho })
      exact hsp.2
    | false =>
      dsimp only
      let H0 := max (nodesMaxHeight nodes) (arcsMaxHeight (((.root, 0), rp, .id) :: arcs))
      have hsp := ls10SpliceArcs_height_and_atoms ev H0 ⟨nid, nodes, [], []⟩
        (((.root, 0), rp, .id) :: arcs) true
        (by rw [netMaxHeight_le_iff]; exact ⟨fun nd hnd => Nat.le_trans (foldl_max_mem_le (fun nd : LS10Node SymDag => nd.wire.height) _ 0 hnd) (Nat.le_max_left _ _), fun _ h => nomatch h⟩)
        ⟨hraw.1, fun _ h => nomatch h⟩
        (fun e he => Nat.le_trans (foldl_max_mem_le (fun e : LS10Arc SymDag => e.2.2.height) _ 0 he) (Nat.le_max_right _ _))
        (fun e he => by rcases List.mem_cons.mp he with rfl | ho; { trivial }; { exact hraw.2 e ho })
      exact hsp.2
  have hstep : ∀ (net net' : LS10Net SymDag) (dec : LS10Decision),
      netAllBaseAtoms net →
      ls10Step (symDagOpsWithEval ev) net = some (net', dec) →
      netMaxHeight net' ≤ netMaxHeight net + 22 ∧ netAllBaseAtoms net' := by
    intro net net' dec hb hs
    unfold ls10Step at hs
    cases htd : net.todo with
    | nil => rw [htd] at hs; cases hs
    | cons pq rest =>
      rw [htd] at hs; dsimp only at hs; rcases pq with ⟨i, j⟩
      let H := netMaxHeight net
      have hH_iff := (netMaxHeight_le_iff net H).mp (Nat.le_refl H)
      unfold ls10FirePair at hs
      cases hni : ls10LookupNode net.nodes i with
      | none => rw [hni] at hs; cases hs
      | some ni =>
        cases hnj : ls10LookupNode net.nodes j with
        | none => rw [hni, hnj] at hs; cases hs
        | some nj =>
          cases hmate : ls10LookupMate net.mates (.nd i, 0) with
          | none => rw [hni, hnj, hmate] at hs; cases hs
          | some mw =>
            rcases mw with ⟨mp, w⟩
            rw [hni, hnj, hmate] at hs; dsimp only at hs
            have hwa_h : ni.wire.height ≤ H := hH_iff.1 ni (mem_of_lookupNode hni)
            have hwb_h : nj.wire.height ≤ H := hH_iff.1 nj (mem_of_lookupNode hnj)
            have hw_h : w.height ≤ H := hH_iff.2 ((.nd i, 0), mp, w) (mem_of_lookupMate hmate)
            have hwa_b : ni.wire.allBaseAtoms := hb.1 ni (mem_of_lookupNode hni)
            have hwb_b : nj.wire.allBaseAtoms := hb.1 nj (mem_of_lookupNode hnj)
            have hw_b : w.allBaseAtoms := hb.2 ((.nd i, 0), mp, w) (mem_of_lookupMate hmate)
            let mates0 := net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))
            have hsub0 : ∀ m ∈ mates0, m ∈ net.mates := fun m hm => (List.mem_filter.mp hm).1
            have hlp := liftAux_length_and_props i j ni.tag nj.tag mates0
            dsimp only [mates0] at hlp
            generalize hp1 : ls10LiftAux i j i ni.tag (net.mates.filter (fun e => e.1 != (.nd i, 0) && e.1 != (.nd j, 0))) [] = res1 at hs hlp
            rcases res1 with ⟨mates1, arcs1⟩
            dsimp only at hlp
            generalize hp2 : ls10LiftAux i j j nj.tag mates1 arcs1 = res2 at hs hlp
            rcases res2 with ⟨mates2, arcs⟩
            dsimp only at hlp
            rcases hlp with ⟨harcs_len, harcs_from, hm2_sub⟩
            have harcs_h : ∀ e ∈ arcs, e.2.2.height ≤ H := fun e he => by
              rcases harcs_from e he with ⟨m, hm, heq⟩; rw [heq]; exact hH_iff.2 m (hsub0 m hm)
            have harcs_b : ∀ e ∈ arcs, e.2.2.allBaseAtoms := fun e he => by
              rcases harcs_from e he with ⟨m, hm, heq⟩; rw [heq]; exact hb.2 m (hsub0 m hm)
            have hm2_h : ∀ m ∈ mates2, m.2.2.height ≤ H := fun m hm => hH_iff.2 m (hsub0 m (hm2_sub m hm))
            have hm2_b : ∀ m ∈ mates2, m.2.2.allBaseAtoms := fun m hm => hb.2 m (hsub0 m (hm2_sub m hm))
            -- All 12 branches have `sockArcs.length ≤ 8` and pre-splice heights `≤ H + 3` (`DupLam`: node wire `≤ H + 3`, splice arcs `≤ H`!)
            -- Hence post-splice `netMaxHeight ≤ (H + 3) + 2 * 8 + 3 = H + 22`!
            by_cases h1 : (ni.tag == .ep || nj.tag == .en) = true
            · simp only [h1, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
              have hfold_era : ∀ (xs : List (LS10Port × Bool)) (nc : Nat) (ns : List (LS10Node SymDag)) (as0 : List (LS10Arc SymDag)),
                  (∀ nd ∈ ns, nd.wire.height ≤ H ∧ nd.wire.allBaseAtoms) →
                  (∀ e ∈ as0, e.2.2.height ≤ H ∧ e.2.2.allBaseAtoms) →
                  let r := xs.foldl (fun (acc : Nat × List (LS10Node SymDag) × List (LS10Arc SymDag)) epPair =>
                    let (nc, ns, as0) := acc; let (endP, pol) := epPair
                    (nc + 1, ⟨nc, if pol then .ep else .en, (symDagOpsWithEval ev).wId⟩ :: ns, (endP, (.nd nc, 0), (symDagOpsWithEval ev).wId) :: as0)) (nc, ns, as0)
                  r.2.2.length ≤ as0.length + xs.length ∧
                  (∀ nd ∈ r.2.1, nd.wire.height ≤ H ∧ nd.wire.allBaseAtoms) ∧
                  (∀ e ∈ r.2.2, e.2.2.height ≤ H ∧ e.2.2.allBaseAtoms) := by
                intro xs; induction xs with
                | nil => intro _ _ _ hn ha; simp only [List.foldl_nil, List.length_nil, Nat.add_zero]; exact ⟨Nat.le_refl _, hn, ha⟩
                | cons x xs ih =>
                  intro nc ns as0 hn ha; rcases x with ⟨endP, pol⟩; simp only [List.foldl_cons]
                  have hr := ih (nc + 1) (⟨nc, if pol then .ep else .en, (symDagOpsWithEval ev).wId⟩ :: ns) ((endP, (.nd nc, 0), (symDagOpsWithEval ev).wId) :: as0)
                    (fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | ho; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact hn nd ho })
                    (fun e he => by rcases List.mem_cons.mp he with rfl | ho; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ha e ho })
                  simp only [List.length_cons] at hr ⊢; exact ⟨by omega, hr.2⟩
              have hzl : (List.zip (if ni.tag == .ep then [((.sk j, 1) : LS10Port), (.sk j, 2)] else [(.sk i, 1), (.sk i, 2)])
                  (if ni.tag == .ep then auxPols nj.tag else auxPols ni.tag)).length ≤ 2 := by
                rw [List.length_zip]; cases ni.tag == .ep <;> simp <;> omega
              have he0 := hfold_era
                (List.zip (if ni.tag == .ep then [((.sk j, 1) : LS10Port), (.sk j, 2)] else [(.sk i, 1), (.sk i, 2)])
                          (if ni.tag == .ep then auxPols nj.tag else auxPols ni.tag))
                net.nid (net.nodes.filter (fun nd => nd.id != i && nd.id != j)) arcs
                (fun nd hnd => ⟨hH_iff.1 nd (List.mem_filter.mp hnd).1, hb.1 nd (List.mem_filter.mp hnd).1⟩)
                (fun e he => ⟨harcs_h e he, harcs_b e he⟩)
              generalize List.foldl _ _ _ = r at he0 ⊢; rcases r with ⟨niC, nds, acs⟩
              dsimp only at he0
              have hsp := ls10SpliceArcs_height_and_atoms ev H ⟨niC, nds, mates2, rest⟩ acs false
                ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => (he0.2.1 nd h).1, hm2_h⟩)
                ⟨fun nd h => (he0.2.1 nd h).2, hm2_b⟩ (fun e h => (he0.2.2 e h).1) (fun e h => (he0.2.2 e h).2)
              have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 6 := by
                have := List.length_filter_le (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) acs; omega
              exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
            · have h1f : (ni.tag == .ep || nj.tag == .en) = false := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hs
              by_cases h2 : (ni.tag == .LA && (nj.tag == .A || nj.tag == .FR || nj.tag == .NN)) = true
              · simp only [h2, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                let an := net.nid; let cn := net.nid + 1
                let bAux : List (LS10Arc SymDag) := match auxPols nj.tag with
                  | [] => [] | [_] => [((.sk j, 1), (.nd cn, 1), .id)]
                  | _ :: _ :: _ => [((.sk j, 1), (.nd cn, 1), .id), ((.sk j, 2), (.nd cn, 2), .id)]
                let acs : List (LS10Arc SymDag) := [((.sk i, 1), (.nd an, 1), .id), ((.sk i, 2), (.nd an, 0), .id), ((.nd an, 2), (.nd cn, 0), w)] ++ bAux ++ arcs
                have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 8 := by
                  have hbl : bAux.length ≤ 2 := by dsimp only [bAux]; cases auxPols nj.tag with | nil => simp | cons _ ps => cases ps <;> simp
                  dsimp only [acs]; rw [List.append_assoc, List.filter_append, List.length_append]
                  have h3f : (([((.sk i, 1), (.nd an, 1), .id), ((.sk i, 2), (.nd an, 0), .id), ((.nd an, 2), (.nd cn, 0), w)] : List (LS10Arc SymDag)).filter
                      (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 2 := by rfl
                  have hlt := List.length_filter_le (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) (bAux ++ arcs)
                  rw [List.length_append] at hlt; omega
                have hsp := ls10SpliceArcs_height_and_atoms ev H
                  ⟨net.nid + 2, ⟨cn, nj.tag, .id⟩ :: ⟨an, .A, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ acs false
                  ((netMaxHeight_le_iff _ H).mpr ⟨fun nd hnd => by simp only [List.mem_cons] at hnd; rcases hnd with rfl | rfl | ho ; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact hH_iff.1 nd (List.mem_filter.mp ho).1 }, hm2_h⟩)
                  ⟨fun nd hnd => by simp only [List.mem_cons] at hnd; rcases hnd with rfl | rfl | ho ; { trivial }; { trivial }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                  (fun e he => by
                    simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with ((rfl | rfl | rfl) | hbx) | ha
                    · exact Nat.zero_le H
                    · exact Nat.zero_le H
                    · exact hw_h
                    · dsimp only [bAux] at hbx
                      cases htag : auxPols nj.tag with
                      | nil => rw [htag] at hbx; cases hbx
                      | cons _ ps =>
                        rw [htag] at hbx
                        cases ps with
                        | nil => simp at hbx; subst hbx; exact Nat.zero_le H
                        | cons _ _ => simp at hbx; rcases hbx with rfl | rfl <;> exact Nat.zero_le H
                    · exact harcs_h e ha)
                  (fun e he => by
                    simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with ((rfl | rfl | rfl) | hbx) | ha
                    · trivial
                    · trivial
                    · exact hw_b
                    · dsimp only [bAux] at hbx
                      cases htag : auxPols nj.tag with
                      | nil => rw [htag] at hbx; cases hbx
                      | cons _ ps =>
                        rw [htag] at hbx
                        cases ps with
                        | nil => simp at hbx; subst hbx; trivial
                        | cons _ _ => simp at hbx; rcases hbx with rfl | rfl <;> trivial
                    · exact harcs_b e ha)
                exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
              · have h2f : (ni.tag == .LA && (nj.tag == .A || nj.tag == .FR || nj.tag == .NN)) = false := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hs
                by_cases h3 : (ni.tag == .L && nj.tag == .FR) = true
                · simp only [h3, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                  let acs : List (LS10Arc SymDag) := [((.nd net.nid, 0), (.sk j, 1), w), ((.sk i, 1), (.nd net.nid, 1), .id), ((.sk i, 2), (.nd net.nid, 2), .id)] ++ arcs
                  have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 7 := by
                    have hlen : acs.length ≤ 7 := by simp only [acs, List.length_append, List.length_cons, List.length_nil]; omega
                    exact Nat.le_trans (List.length_filter_le _ acs) hlen
                  have hsp := ls10SpliceArcs_height_and_atoms ev H
                    ⟨net.nid + 1, ⟨net.nid, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ acs false
                    ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => by rcases List.mem_cons.mp h with rfl | ho; { exact Nat.zero_le H }; { exact hH_iff.1 nd (List.mem_filter.mp ho).1 }, hm2_h⟩)
                    ⟨fun nd h => by rcases List.mem_cons.mp h with rfl | ho; { trivial }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                    (fun e he => by simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl) | ha ; { exact hw_h }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact harcs_h e ha })
                    (fun e he => by simp only [acs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl) | ha ; { exact hw_b }; { trivial }; { trivial }; { exact harcs_b e ha })
                  exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                · have h3f : (ni.tag == .L && nj.tag == .FR) = false := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hs
                  by_cases h4 : (ni.tag == .NP && nj.tag == .NN) = true
                  · simp only [h4, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                    let acs : List (LS10Arc SymDag) := ((.sk i, 1), (.sk j, 1), w) :: arcs
                    have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 5 := by
                      have hlen : acs.length ≤ 5 := by simp only [acs, List.length_cons]; omega
                      exact Nat.le_trans (List.length_filter_le _ acs) hlen
                    have hsp := ls10SpliceArcs_height_and_atoms ev H
                      ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ acs false
                      ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => hH_iff.1 nd (List.mem_filter.mp h).1, hm2_h⟩)
                      ⟨fun nd h => hb.1 nd (List.mem_filter.mp h).1, hm2_b⟩
                      (fun e he => by rcases List.mem_cons.mp he with rfl | ha; { exact hw_h }; { exact harcs_h e ha })
                      (fun e he => by rcases List.mem_cons.mp he with rfl | ha; { exact hw_b }; { exact harcs_b e ha })
                    exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                  · have h4f : (ni.tag == .NP && nj.tag == .NN) = false := Bool.eq_false_iff.mpr h4
                    simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hs
                    by_cases h5 : (ni.tag == .L && nj.tag == .NN) = true
                    · simp only [h5, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                      let c0 := net.nid
                      let p5 : List (LS10Arc SymDag) := [((.nd c0, 0), (.sk j, 1), w), ((.sk i, 1), (.nd (c0+1), 0), .id), ((.sk i, 2), (.nd (c0+2), 0), .id),
                        ((.nd (c0+1), 1), (.nd c0, 1), .id), ((.nd (c0+2), 1), (.nd c0, 2), .id)]
                      have hfl : ((p5 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 7 := by
                        have := filter_length_le_add (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) p5 arcs
                        have hp5f : (p5.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 3 := by rfl
                        omega
                      have hsp := ls10SpliceArcs_height_and_atoms ev H
                        ⟨c0 + 3, ⟨c0+2, .NN, .id⟩ :: ⟨c0+1, .NP, .id⟩ :: ⟨c0, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ (p5 ++ arcs) false
                        ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | ho ; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact hH_iff.1 nd (List.mem_filter.mp ho).1 }, hm2_h⟩)
                        ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | ho ; { trivial }; { trivial }; { trivial }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                        (fun e he => by simp only [p5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl) | ha ; { exact hw_h }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact harcs_h e ha })
                        (fun e he => by simp only [p5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl) | ha ; { exact hw_b }; { trivial }; { trivial }; { trivial }; { trivial }; { exact harcs_b e ha })
                      exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                    · have h5f : (ni.tag == .L && nj.tag == .NN) = false := Bool.eq_false_iff.mpr h5
                      simp only [h5f, Bool.false_eq_true, ↓reduceIte] at hs
                      by_cases h6 : (ni.tag == .NP && (nj.tag == .A || nj.tag == .FR || nj.tag == .N)) = true
                      · simp only [h6, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                        have hfold_np : ∀ (xs : List ((LS10Port × Nat) × Bool)) (nc : Nat) (ns : List (LS10Node SymDag)) (as0 : List (LS10Arc SymDag)),
                            (∀ nd ∈ ns, nd.wire.height ≤ H ∧ nd.wire.allBaseAtoms) →
                            (∀ e ∈ as0, e.2.2.height ≤ H ∧ e.2.2.allBaseAtoms) →
                            let r := xs.foldl (fun (acc : Nat × List (LS10Node SymDag) × List (LS10Arc SymDag)) item =>
                              let (nc, ns, as0) := acc; let ((endP, slot), pol) := item
                              (nc + 1, ⟨nc, if pol then .NP else .NN, (symDagOpsWithEval ev).wId⟩ :: ns,
                               ((.nd nc, 0), endP, (symDagOpsWithEval ev).wId) :: ((.nd net.nid, slot), (.nd nc, 1), (symDagOpsWithEval ev).wId) :: as0)) (nc, ns, as0)
                            (r.2.2.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤
                              (as0.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length + xs.length ∧
                            (∀ nd ∈ r.2.1, nd.wire.height ≤ H ∧ nd.wire.allBaseAtoms) ∧
                            (∀ e ∈ r.2.2, e.2.2.height ≤ H ∧ e.2.2.allBaseAtoms) := by
                          intro xs; induction xs with
                          | nil => intro _ _ _ hn ha; simp only [List.foldl_nil, List.length_nil, Nat.add_zero]; exact ⟨Nat.le_refl _, hn, ha⟩
                          | cons it its ih =>
                            intro nc ns as0 hn ha; rcases it with ⟨⟨endP, slot⟩, pol⟩; simp only [List.foldl_cons]
                            have hr := ih (nc + 1) (⟨nc, if pol then .NP else .NN, (symDagOpsWithEval ev).wId⟩ :: ns)
                              (((.nd nc, 0), endP, (symDagOpsWithEval ev).wId) :: ((.nd net.nid, slot), (.nd nc, 1), (symDagOpsWithEval ev).wId) :: as0)
                              (fun nd h => by rcases List.mem_cons.mp h with rfl | ho; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact hn nd ho })
                              (fun e he => by simp only [List.mem_cons] at he; rcases he with rfl | rfl | ho ; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ha e ho })
                            have hflt : ((((.nd nc, 0), endP, (symDagOpsWithEval ev).wId) :: ((.nd net.nid, slot), (.nd nc, 1), (symDagOpsWithEval ev).wId) :: as0).filter
                                (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤
                                (as0.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length + 1 := by
                              rw [List.filter_cons, List.filter_cons]
                              have hs1 : (isSkPort (.nd nc, 0) || isSkPort endP) = isSkPort endP := rfl
                              have hs2 : (isSkPort (.nd net.nid, slot) || isSkPort (.nd nc, 1)) = false := rfl
                              rw [hs1, hs2]
                              cases isSkPort endP <;> simp
                            have hr1 := hr.1
                            simp only [List.length_cons] at hr1 ⊢
                            exact ⟨Nat.le_trans hr1 (Nat.le_trans (Nat.add_le_add_right hflt its.length) (by omega)), hr.2⟩
                        have hzl : (List.zip (List.zip [((.sk j, 1) : LS10Port), (.sk j, 2)] [1, 2]) (auxPols nj.tag)).length ≤ 2 := by
                          rw [List.length_zip, List.length_zip]; simp; omega
                        have hnd0_p : (⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else (symDagOpsWithEval ev).wId⟩ : LS10Node SymDag).wire.height ≤ H ∧
                            (⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else (symDagOpsWithEval ev).wId⟩ : LS10Node SymDag).wire.allBaseAtoms := by
                          dsimp only; cases nj.tag == .N ; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨hwb_h, hwb_b⟩ }
                        have hnp := hfold_np (List.zip (List.zip [((.sk j, 1) : LS10Port), (.sk j, 2)] [1, 2]) (auxPols nj.tag)) (net.nid + 1)
                          (⟨net.nid, nj.tag, if nj.tag == .N then nj.wire else (symDagOpsWithEval ev).wId⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j))
                          (((.sk i, 1), (.nd net.nid, 0), w) :: arcs)
                          (fun nd h => by rcases List.mem_cons.mp h with rfl | ho; { exact hnd0_p }; { exact ⟨hH_iff.1 nd (List.mem_filter.mp ho).1, hb.1 nd (List.mem_filter.mp ho).1⟩ })
                          (fun e he => by rcases List.mem_cons.mp he with rfl | ha; { exact ⟨hw_h, hw_b⟩ }; { exact ⟨harcs_h e ha, harcs_b e ha⟩ })
                        generalize List.foldl _ _ _ = r at hnp ⊢; rcases r with ⟨niC, nds, acs⟩
                        dsimp only at hnp
                        have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 7 := by
                          have h1' := List.length_filter_le (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) (((.sk i, 1), (.nd net.nid, 0), w) :: arcs)
                          simp only [List.length_cons] at h1'; omega
                        have hsp := ls10SpliceArcs_height_and_atoms ev H ⟨niC, nds, mates2, rest⟩ acs false
                          ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => (hnp.2.1 nd h).1, hm2_h⟩)
                          ⟨fun nd h => (hnp.2.1 nd h).2, hm2_b⟩ (fun e h => (hnp.2.2 e h).1) (fun e h => (hnp.2.2 e h).2)
                        exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                      · have h6f : (ni.tag == .NP && (nj.tag == .A || nj.tag == .FR || nj.tag == .N)) = false := Bool.eq_false_iff.mpr h6
                        simp only [h6f, Bool.false_eq_true, ↓reduceIte] at hs
                        by_cases h7 : (ni.tag == .P && (nj.tag == .FR || nj.tag == .NN)) = true
                        · simp only [h7, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                          let c0 := net.nid
                          let p7 : List (LS10Arc SymDag) := [((.sk i, 1), (.nd c0, 0), .id), ((.sk i, 2), (.nd (c0+1), 0), .id),
                            ((.nd (c0+2), 0), (.sk j, 1), w), ((.nd c0, 1), (.nd (c0+2), 1), .id), ((.nd (c0+1), 1), (.nd (c0+2), 2), .id)]
                          have hfl : ((p7 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 7 := by
                            have := filter_length_le_add (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) p7 arcs
                            have hp7f : (p7.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 3 := by rfl
                            omega
                          have hsp := ls10SpliceArcs_height_and_atoms ev H
                            ⟨c0 + 3, ⟨c0+2, .P, ni.wire⟩ :: ⟨c0+1, nj.tag, .id⟩ :: ⟨c0, nj.tag, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ (p7 ++ arcs) false
                            ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | ho ; { exact hwa_h }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact hH_iff.1 nd (List.mem_filter.mp ho).1 }, hm2_h⟩)
                            ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | ho ; { exact hwa_b }; { trivial }; { trivial }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                            (fun e he => by simp only [p7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl) | ha ; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact hw_h }; { exact Nat.zero_le H }; { exact Nat.zero_le H }; { exact harcs_h e ha })
                            (fun e he => by simp only [p7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl) | ha ; { trivial }; { trivial }; { exact hw_b }; { trivial }; { trivial }; { exact harcs_b e ha })
                          exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                        · have h7f : (ni.tag == .P && (nj.tag == .FR || nj.tag == .NN)) = false := Bool.eq_false_iff.mpr h7
                          simp only [h7f, Bool.false_eq_true, ↓reduceIte] at hs
                          by_cases h8 : (ni.tag == .L && nj.tag == .A) = true
                          · simp only [h8, ↓reduceIte] at hs
                            cases hcmp : DyadPos.cmp ((symDagOpsWithEval ev).wEvalPt w DyadPos.one) DyadPos.one with
                            | gt =>
                              rw [hcmp] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                              let v := SymDag.compSmart w.liftSmart .xGen
                              have hv_h : v.height ≤ H + 2 := by
                                dsimp only [v]
                                have h1' := SymDag.height_compSmart w.liftSmart .xGen
                                have h2' := SymDag.height_liftSmart w
                                have hx0 : SymDag.xGen.height = 0 := rfl; omega
                              have hv_b : v.allBaseAtoms := SymDag.allBaseAtoms_compSmart (SymDag.allBaseAtoms_liftSmart hw_b) trivial
                              let acs : List (LS10Arc SymDag) := ((.sk i, 1), (.sk j, 1), v) :: ((.sk i, 2), (.sk j, 2), v) :: arcs
                              have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 6 := by
                                have hlen : acs.length ≤ 6 := by simp only [acs, List.length_cons]; omega
                                exact Nat.le_trans (List.length_filter_le _ acs) hlen
                              have hsp := ls10SpliceArcs_height_and_atoms ev (H + 2)
                                ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ acs false
                                ((netMaxHeight_le_iff _ (H + 2)).mpr ⟨fun nd h => by have := hH_iff.1 nd (List.mem_filter.mp h).1; omega, fun m h => by have := hm2_h m h; omega⟩)
                                ⟨fun nd h => hb.1 nd (List.mem_filter.mp h).1, hm2_b⟩
                                (fun e he => by simp only [acs, List.mem_cons] at he; rcases he with rfl | rfl | ha ; { exact hv_h }; { exact hv_h }; { exact Nat.le_trans (harcs_h e ha) (by omega) })
                                (fun e he => by simp only [acs, List.mem_cons] at he; rcases he with rfl | rfl | ha ; { exact hv_b }; { exact hv_b }; { exact harcs_b e ha })
                              exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                            | lt | eq =>
                              rw [hcmp] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                              let v := SymDag.compSmart .xGen w
                              have hv_h : v.height ≤ H + 1 := by
                                dsimp only [v]
                                have h1' := SymDag.height_compSmart .xGen w; have hx0 : SymDag.xGen.height = 0 := rfl; omega
                              have hv_b : v.allBaseAtoms := SymDag.allBaseAtoms_compSmart trivial hw_b
                              let acs : List (LS10Arc SymDag) := ((.sk i, 1), (.sk j, 1), v) :: ((.sk i, 2), (.sk j, 2), v) :: arcs
                              have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 6 := by
                                have hlen : acs.length ≤ 6 := by simp only [acs, List.length_cons]; omega
                                exact Nat.le_trans (List.length_filter_le _ acs) hlen
                              have hsp := ls10SpliceArcs_height_and_atoms ev (H + 1)
                                ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ acs false
                                ((netMaxHeight_le_iff _ (H + 1)).mpr ⟨fun nd h => by have := hH_iff.1 nd (List.mem_filter.mp h).1; omega, fun m h => by have := hm2_h m h; omega⟩)
                                ⟨fun nd h => hb.1 nd (List.mem_filter.mp h).1, hm2_b⟩
                                (fun e he => by simp only [acs, List.mem_cons] at he; rcases he with rfl | rfl | ha ; { exact hv_h }; { exact hv_h }; { exact Nat.le_trans (harcs_h e ha) (by omega) })
                                (fun e he => by simp only [acs, List.mem_cons] at he; rcases he with rfl | rfl | ha ; { exact hv_b }; { exact hv_b }; { exact harcs_b e ha })
                              exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                          · have h8f : (ni.tag == .L && nj.tag == .A) = false := Bool.eq_false_iff.mpr h8
                            simp only [h8f, Bool.false_eq_true, ↓reduceIte] at hs
                            by_cases h9 : (ni.tag == .P && nj.tag == .N) = true
                            · simp only [h9, ↓reduceIte] at hs
                              by_cases heq : ((symDagOpsWithEval ev).wEvalPt w ((symDagOpsWithEval ev).wEvalPt ni.wire DyadPos.one) == (symDagOpsWithEval ev).wEvalPt nj.wire DyadPos.one) = true
                              · simp only [heq, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                                let acs : List (LS10Arc SymDag) := ((.sk i, 1), (.sk j, 1), w) :: ((.sk i, 2), (.sk j, 2), w) :: arcs
                                have hfl : (acs.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 6 := by
                                  have hlen : acs.length ≤ 6 := by simp only [acs, List.length_cons]; omega
                                  exact Nat.le_trans (List.length_filter_le _ acs) hlen
                                have hsp := ls10SpliceArcs_height_and_atoms ev H
                                  ⟨net.nid, net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩ acs false
                                  ((netMaxHeight_le_iff _ H).mpr ⟨fun nd h => hH_iff.1 nd (List.mem_filter.mp h).1, hm2_h⟩)
                                  ⟨fun nd h => hb.1 nd (List.mem_filter.mp h).1, hm2_b⟩
                                  (fun e he => by simp only [acs, List.mem_cons] at he; rcases he with rfl | rfl | ha ; { exact hw_h }; { exact hw_h }; { exact harcs_h e ha })
                                  (fun e he => by simp only [acs, List.mem_cons] at he; rcases he with rfl | rfl | ha ; { exact hw_b }; { exact hw_b }; { exact harcs_b e ha })
                                exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                              · have hneq : ((symDagOpsWithEval ev).wEvalPt w ((symDagOpsWithEval ev).wEvalPt ni.wire DyadPos.one) == (symDagOpsWithEval ev).wEvalPt nj.wire DyadPos.one) = false := Bool.eq_false_iff.mpr heq
                                simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                                let u := SymDag.compSmart nj.wire w.invSmart
                                let v := SymDag.compSmart ni.wire w
                                have hu_h : u.height ≤ H + 2 := by dsimp only [u]; have := SymDag.height_compSmart nj.wire w.invSmart; have := SymDag.height_invSmart w; omega
                                have hv_h : v.height ≤ H + 1 := by dsimp only [v]; have := SymDag.height_compSmart ni.wire w; omega
                                have hu_b : u.allBaseAtoms := SymDag.allBaseAtoms_compSmart hwb_b (SymDag.allBaseAtoms_invSmart hw_b)
                                have hv_b : v.allBaseAtoms := SymDag.allBaseAtoms_compSmart hwa_b hw_b
                                let c0 := net.nid
                                let p9 : List (LS10Arc SymDag) :=
                                  [((.sk i, 1), (.nd c0, 0), .id), ((.sk i, 2), (.nd (c0+1), 0), .id),
                                   ((.nd (c0+2), 0), (.sk j, 1), .id), ((.nd (c0+3), 0), (.sk j, 2), .id),
                                   ((.nd c0, 1), (.nd (c0+2), 1), w), ((.nd c0, 2), (.nd (c0+3), 1), w),
                                   ((.nd (c0+1), 1), (.nd (c0+2), 2), w), ((.nd (c0+1), 2), (.nd (c0+3), 2), w)]
                                have hfl : ((p9 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 8 := by
                                  have := filter_length_le_add (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) p9 arcs
                                  have hp9f : (p9.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 4 := by rfl
                                  omega
                                have hsp := ls10SpliceArcs_height_and_atoms ev (H + 2)
                                  ⟨c0 + 4, ⟨c0+3, .P, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .N, u⟩ :: ⟨c0, .N, u⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                  (p9 ++ arcs) false
                                  ((netMaxHeight_le_iff _ (H + 2)).mpr ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | ho ; { dsimp only; omega }; { dsimp only; omega }; { dsimp only; omega }; { dsimp only; omega }; { exact Nat.le_trans (hH_iff.1 nd (List.mem_filter.mp ho).1) (by omega) }, fun m h => by have := hm2_h m h; omega⟩)
                                  ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | ho ; { exact hv_b }; { exact hv_b }; { exact hu_b }; { exact hu_b }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                                  (fun e he => by simp only [p9, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { dsimp only; omega }; { dsimp only; omega }; { dsimp only; omega }; { dsimp only; omega }; { exact Nat.le_trans (harcs_h e ha) (by omega) })
                                  (fun e he => by simp only [p9, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { trivial }; { trivial }; { trivial }; { trivial }; { exact hw_b }; { exact hw_b }; { exact hw_b }; { exact hw_b }; { exact harcs_b e ha })
                                exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                            · have h9f : (ni.tag == .P && nj.tag == .N) = false := Bool.eq_false_iff.mpr h9
                              simp only [h9f, Bool.false_eq_true, ↓reduceIte] at hs
                              by_cases h10 : (ni.tag == .P && nj.tag == .A) = true
                              · simp only [h10, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                                let v := SymDag.compSmart ni.wire w
                                have hv_h : v.height ≤ H + 1 := by dsimp only [v]; have := SymDag.height_compSmart ni.wire w; omega
                                have hv_b : v.allBaseAtoms := SymDag.allBaseAtoms_compSmart hwa_b hw_b
                                let c0 := net.nid
                                let p10 : List (LS10Arc SymDag) :=
                                  [((.sk i, 1), (.nd c0, 0), w), ((.sk i, 2), (.nd (c0+1), 0), w),
                                   ((.nd (c0+2), 0), (.sk j, 1), .id), ((.nd (c0+3), 0), (.sk j, 2), .id),
                                   ((.nd c0, 1), (.nd (c0+2), 1), .id), ((.nd c0, 2), (.nd (c0+3), 1), .id),
                                   ((.nd (c0+1), 1), (.nd (c0+2), 2), .id), ((.nd (c0+1), 2), (.nd (c0+3), 2), .id)]
                                have hfl : ((p10 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 8 := by
                                  have := filter_length_le_add (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) p10 arcs
                                  have hp10f : (p10.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 4 := by rfl
                                  omega
                                have hsp := ls10SpliceArcs_height_and_atoms ev (H + 1)
                                  ⟨c0 + 4, ⟨c0+3, .P, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .A, .id⟩ :: ⟨c0, .A, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                  (p10 ++ arcs) false
                                  ((netMaxHeight_le_iff _ (H + 1)).mpr ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | ho ; { exact hv_h }; { exact hv_h }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.le_trans (hH_iff.1 nd (List.mem_filter.mp ho).1) (by omega) }, fun m h => by have := hm2_h m h; omega⟩)
                                  ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | ho ; { exact hv_b }; { exact hv_b }; { trivial }; { trivial }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                                  (fun e he => by simp only [p10, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { dsimp only; omega }; { dsimp only; omega }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.le_trans (harcs_h e ha) (by omega) })
                                  (fun e he => by simp only [p10, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { exact hw_b }; { exact hw_b }; { trivial }; { trivial }; { trivial }; { trivial }; { trivial }; { trivial }; { exact harcs_b e ha })
                                exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                              · have h10f : (ni.tag == .P && nj.tag == .A) = false := Bool.eq_false_iff.mpr h10
                                simp only [h10f, Bool.false_eq_true, ↓reduceIte] at hs
                                by_cases h11 : (ni.tag == .L && nj.tag == .N) = true
                                · simp only [h11, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                                  let u := SymDag.compSmart nj.wire w.invSmart
                                  let v := SymDag.compSmart .xInv u.liftSmart
                                  have hv_h : v.height ≤ H + 4 := by
                                    have h1' := SymDag.height_compSmart .xInv u.liftSmart
                                    have h2' := SymDag.height_liftSmart u
                                    have h3' := SymDag.height_compSmart nj.wire w.invSmart
                                    have h4' := SymDag.height_invSmart w
                                    have hx0 : SymDag.xInv.height = 0 := rfl
                                    dsimp only [v, u] at h1' h2' h3' h4' ⊢; omega
                                  have hv_b : v.allBaseAtoms := SymDag.allBaseAtoms_compSmart trivial (SymDag.allBaseAtoms_liftSmart (SymDag.allBaseAtoms_compSmart hwb_b (SymDag.allBaseAtoms_invSmart hw_b)))
                                  let c0 := net.nid
                                  let p11 : List (LS10Arc SymDag) :=
                                    [((.nd c0, 0), (.sk j, 1), w), ((.nd (c0+1), 0), (.sk j, 2), w),
                                     ((.sk i, 1), (.nd (c0+2), 0), .id), ((.sk i, 2), (.nd (c0+3), 0), .id),
                                     ((.nd (c0+2), 1), (.nd c0, 1), .id), ((.nd (c0+2), 2), (.nd (c0+1), 1), .id),
                                     ((.nd (c0+3), 1), (.nd c0, 2), .id), ((.nd (c0+3), 2), (.nd (c0+1), 2), .id)]
                                  have hfl : ((p11 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 8 := by
                                    have := filter_length_le_add (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) p11 arcs
                                    have hp11f : (p11.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 4 := by rfl
                                    omega
                                  have hsp_full : netMaxHeight (ls10SpliceArcs (symDagOpsWithEval ev)
                                      ⟨c0 + 4, ⟨c0+3, .N, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .L, .id⟩ :: ⟨c0, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                      (p11 ++ arcs) false) ≤ H + 22 ∧
                                      netAllBaseAtoms (ls10SpliceArcs (symDagOpsWithEval ev)
                                      ⟨c0 + 4, ⟨c0+3, .N, v⟩ :: ⟨c0+2, .P, v⟩ :: ⟨c0+1, .L, .id⟩ :: ⟨c0, .L, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                      (p11 ++ arcs) false) := by
                                    have hsp_node_indep : ∀ (ns : List (LS10Node SymDag)),
                                        (∀ nd ∈ ns, nd.wire.height ≤ H + 22 ∧ nd.wire.allBaseAtoms) →
                                        netMaxHeight (ls10SpliceArcs (symDagOpsWithEval ev) ⟨c0 + 4, ns, mates2, rest⟩ (p11 ++ arcs) false) ≤ H + 22 ∧
                                        netAllBaseAtoms (ls10SpliceArcs (symDagOpsWithEval ev) ⟨c0 + 4, ns, mates2, rest⟩ (p11 ++ arcs) false) := by
                                      intro ns hns
                                      have hlink2 : ∀ (n : LS10Net SymDag) (a b : LS10Port) (ww : SymDag),
                                          netMaxHeight n ≤ H + 22 → netAllBaseAtoms n → ww.height + 1 ≤ H + 22 → ww.allBaseAtoms →
                                          netMaxHeight (ls10LinkPorts (symDagOpsWithEval ev) n a b ww) ≤ H + 22 ∧
                                          netAllBaseAtoms (ls10LinkPorts (symDagOpsWithEval ev) n a b ww) := by
                                        intro n a b ww hn hnb hww hwwb; unfold ls10LinkPorts
                                        by_cases hab : (a == b) = true
                                        · simp [hab]; exact ⟨hn, hnb⟩
                                        · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
                                          simp only [habf, Bool.false_eq_true, ↓reduceIte]
                                          rw [netMaxHeight_le_iff] at hn ⊢
                                          refine ⟨⟨hn.1, fun e he => ?_⟩, ⟨hnb.1, fun e he => ?_⟩⟩
                                          · simp only [List.mem_cons] at he
                                            rcases he with rfl | rfl | hm; { dsimp only; omega }; { dsimp only [symDagOpsWithEval]; have := SymDag.height_invSmart ww; omega }; { exact hn.2 e hm }
                                          · simp only [List.mem_cons] at he
                                            rcases he with rfl | rfl | hm; { exact hwwb }; { exact SymDag.allBaseAtoms_invSmart hwwb }; { exact hnb.2 e hm }
                                      have hfd2 : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                          netMaxHeight n ≤ H + 22 → netAllBaseAtoms n → (∀ e ∈ xs, e.2.2.height + 1 ≤ H + 22 ∧ e.2.2.allBaseAtoms) →
                                          netMaxHeight (xs.foldl (fun n (a, b, ww) => ls10LinkPorts (symDagOpsWithEval ev) n a b ww) n) ≤ H + 22 ∧
                                          netAllBaseAtoms (xs.foldl (fun n (a, b, ww) => ls10LinkPorts (symDagOpsWithEval ev) n a b ww) n) := by
                                        intro xs; induction xs with
                                        | nil => intro n hn hnb _; exact ⟨hn, hnb⟩
                                        | cons x xs ih =>
                                          intro n hn hnb hall; rcases x with ⟨a, b, ww⟩; simp only [List.foldl_cons]
                                          have h1' := hlink2 n a b ww hn hnb (hall _ (List.Mem.head _)).1 (hall _ (List.Mem.head _)).2
                                          exact ih _ h1'.1 h1'.2 (fun e he => hall e (List.Mem.tail _ he))
                                      let sockArcs := (p11 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)
                                      let adj := ls10BuildAdj (symDagOpsWithEval ev) sockArcs
                                      have hadj_len : adj.length = 2 * sockArcs.length := length_ls10BuildAdj _ sockArcs
                                      have hp11_hb : ∀ e ∈ p11 ++ arcs, e.2.2.height ≤ H ∧ e.2.2.allBaseAtoms := by
                                        intro e he; simp only [p11, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
                                        rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { exact ⟨hw_h, hw_b⟩ }; { exact ⟨hw_h, hw_b⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨Nat.zero_le H, trivial⟩ }; { exact ⟨harcs_h e ha, harcs_b e ha⟩ }
                                      have hadj_p : ∀ e ∈ adj, e.2.2.height ≤ H + 1 ∧ e.2.2.allBaseAtoms := by
                                        intro e he; rw [mem_ls10BuildAdj] at he
                                        rcases he with hm | ⟨a, b, ww, hm, rfl⟩
                                        · have h1' := hp11_hb e (List.mem_filter.mp hm).1; exact ⟨by omega, h1'.2⟩
                                        · have h1' := hp11_hb (a, b, ww) (List.mem_filter.mp hm).1
                                          have h2' := SymDag.height_invSmart ww
                                          dsimp only at h1' ⊢
                                          exact ⟨by omega, SymDag.allBaseAtoms_invSmart h1'.2⟩
                                      have hfsp2 : ∀ (xs : List (LS10Arc SymDag)) (n : LS10Net SymDag),
                                          netMaxHeight n ≤ H + 22 → netAllBaseAtoms n → (∀ st ∈ xs, st ∈ adj) →
                                          netMaxHeight (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) ≤ H + 22 ∧
                                          netAllBaseAtoms (xs.foldl (ls10SpliceStep (symDagOpsWithEval ev) adj) n) := by
                                        intro xs; induction xs with
                                        | nil => intro n hn hnb _; exact ⟨hn, hnb⟩
                                        | cons x xs ih =>
                                          intro n hn hnb hall; simp only [List.foldl_cons]
                                          have h1' : netMaxHeight (ls10SpliceStep (symDagOpsWithEval ev) adj n x) ≤ H + 22 ∧
                                                     netAllBaseAtoms (ls10SpliceStep (symDagOpsWithEval ev) adj n x) := by
                                            rcases x with ⟨a, cur0, w0⟩; unfold ls10SpliceStep; dsimp only
                                            cases ls10LookupMate n.mates a with
                                            | some _ => exact ⟨hn, hnb⟩
                                            | none =>
                                              dsimp only
                                              have hst := hadj_p _ (hall _ (List.Mem.head _))
                                              have hwk := ls10SpliceWalk_height_and_atoms ev (H + 1) adj (fun e he => (hadj_p e he).1) (fun e he => (hadj_p e he).2) (adj.length + 1) a cur0 w0 hst.2
                                              have hst1 := hst.1; have hwk1 := hwk.1
                                              dsimp only at hst1 hwk1
                                              dsimp only [sockArcs] at hadj_len
                                              exact hlink2 n a _ _ hn hnb (by omega) hwk.2
                                          exact ih _ h1'.1 h1'.2 (fun st hs => hall st (List.Mem.tail _ hs))
                                      unfold ls10SpliceArcs; simp only [Bool.false_eq_true, ↓reduceIte]
                                      have h0 := hfd2 ((p11 ++ arcs).filter (fun e => !isSkPort e.1 && !isSkPort e.2.1)) ⟨c0 + 4, ns, mates2, rest⟩
                                        ((netMaxHeight_le_iff _ _).mpr ⟨fun nd h => (hns nd h).1, fun m h => by have := hm2_h m h; omega⟩)
                                        ⟨fun nd h => (hns nd h).2, hm2_b⟩
                                        (fun e he => by have h1' := hp11_hb e (List.mem_filter.mp he).1; have h1h := h1'.1; exact ⟨by omega, h1'.2⟩)
                                      exact hfsp2 _ _ h0.1 h0.2 (fun st hs => (List.mem_filter.mp hs).1)
                                    apply hsp_node_indep
                                    intro nd hnd; simp only [List.mem_cons] at hnd
                                    rcases hnd with rfl | rfl | rfl | rfl | ho
                                    · exact ⟨by dsimp only; omega, hv_b⟩
                                    · exact ⟨by dsimp only; omega, hv_b⟩
                                    · exact ⟨Nat.zero_le _, trivial⟩
                                    · exact ⟨Nat.zero_le _, trivial⟩
                                    · exact ⟨Nat.le_trans (hH_iff.1 nd (List.mem_filter.mp ho).1) (by omega), hb.1 nd (List.mem_filter.mp ho).1⟩
                                  exact hsp_full
                                · have h11f : (ni.tag == .L && nj.tag == .N) = false := Bool.eq_false_iff.mpr h11
                                  simp only [h11f, Bool.false_eq_true, ↓reduceIte] at hs
                                  by_cases h12 : (ni.tag == .LA && nj.tag == .N) = true
                                  · simp only [h12, ↓reduceIte] at hs; injection hs with hp'; injection hp' with hn' _; subst hn'
                                    let v := SymDag.compSmart nj.wire w.invSmart
                                    have hv_h : v.height ≤ H + 2 := by dsimp only [v]; have := SymDag.height_compSmart nj.wire w.invSmart; have := SymDag.height_invSmart w; omega
                                    have hv_b : v.allBaseAtoms := SymDag.allBaseAtoms_compSmart hwb_b (SymDag.allBaseAtoms_invSmart hw_b)
                                    let c0 := net.nid
                                    let p12 : List (LS10Arc SymDag) :=
                                      [((.nd c0, 0), (.sk j, 1), w), ((.nd (c0+1), 0), (.sk j, 2), w),
                                       ((.sk i, 1), (.nd (c0+2), 0), .id), ((.sk i, 2), (.nd (c0+3), 0), .id),
                                       ((.nd (c0+2), 1), (.nd c0, 1), .id), ((.nd (c0+2), 2), (.nd (c0+1), 1), .id),
                                       ((.nd (c0+3), 1), (.nd c0, 2), .id), ((.nd (c0+3), 2), (.nd (c0+1), 2), .id)]
                                    have hfl : ((p12 ++ arcs).filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length ≤ 8 := by
                                      have := filter_length_le_add (fun e : LS10Arc SymDag => isSkPort e.1 || isSkPort e.2.1) p12 arcs
                                      have hp12f : (p12.filter (fun e => isSkPort e.1 || isSkPort e.2.1)).length = 4 := by rfl
                                      omega
                                    have hsp := ls10SpliceArcs_height_and_atoms ev (H + 2)
                                      ⟨c0 + 4, ⟨c0+3, .N, v⟩ :: ⟨c0+2, .N, v⟩ :: ⟨c0+1, .LA, .id⟩ :: ⟨c0, .LA, .id⟩ :: net.nodes.filter (fun nd => nd.id != i && nd.id != j), mates2, rest⟩
                                      (p12 ++ arcs) false
                                      ((netMaxHeight_le_iff _ (H + 2)).mpr ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | ho ; { exact hv_h }; { exact hv_h }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.le_trans (hH_iff.1 nd (List.mem_filter.mp ho).1) (by omega) }, fun m h => by have := hm2_h m h; omega⟩)
                                      ⟨fun nd h => by simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | ho ; { exact hv_b }; { exact hv_b }; { trivial }; { trivial }; { exact hb.1 nd (List.mem_filter.mp ho).1 }, hm2_b⟩
                                      (fun e he => by simp only [p12, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { dsimp only; omega }; { dsimp only; omega }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.zero_le _ }; { exact Nat.le_trans (harcs_h e ha) (by omega) })
                                      (fun e he => by simp only [p12, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ha ; { exact hw_b }; { exact hw_b }; { trivial }; { trivial }; { trivial }; { trivial }; { trivial }; { trivial }; { exact harcs_b e ha })
                                    exact ⟨Nat.le_trans hsp.1 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega), hsp.2⟩
                                  · have h12f : (ni.tag == .LA && nj.tag == .N) = false := Bool.eq_false_iff.mpr h12
                                    simp only [h12f, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
  have hrun : ∀ (u : Nat) (net0 netU : LS10Net SymDag) (decs : List LS10Decision),
      netAllBaseAtoms net0 →
      ls10Run (symDagOpsWithEval ev) u net0 = some (netU, decs) →
      netMaxHeight netU ≤ netMaxHeight net0 + 22 * u ∧ netAllBaseAtoms netU := by
    intro u; induction u with
    | zero =>
      intro net0 netU decs hb hr; unfold ls10Run at hr
      injection hr with hp; injection hp with h1 _; subst h1; exact ⟨by omega, hb⟩
    | succ u ih =>
      intro net0 netU decs hb hr; unfold ls10Run at hr
      cases hst : ls10Step (symDagOpsWithEval ev) net0 with
      | none => rw [hst] at hr; cases hr
      | some res1 =>
        rcases res1 with ⟨net1, dec1⟩; rw [hst] at hr; dsimp only at hr
        cases hrr : ls10Run (symDagOpsWithEval ev) u net1 with
        | none => rw [hrr] at hr; cases hr
        | some res2 =>
          rcases res2 with ⟨netF, dsF⟩; rw [hrr] at hr; dsimp only at hr
          injection hr with hp; injection hp with h1 _; subst h1
          have hs1 := hstep net0 net1 dec1 hb hst
          have hr2 := ih net1 netF dsF hs1.2 hrr
          exact ⟨by omega, hr2.2⟩
  exact ⟨hcomp_b, hstep, hrun⟩

-- =============================================================================
-- 5D. End-to-End Operational `DetPolyRAM(n + u)` Capstones & Pure-Kernel Witnesses
-- =============================================================================

/-- Headline Theorem 5 (`theorem_operational_ls10_ddMul_implies_detPolyRAM`):
    **ZERO `Classical.choice` (`[propext, Quot.sound]` ONLY!)**
    End-to-End Operational Highway #2 Capstone directly from a concrete `u`-step `LS10` trace!
    Given ANY concrete `u`-step `LS10` trace starting from compiled term `t` (with initial height `h0`),
    a `GlobalCompMeasure M` bounded on base atoms `{id, xGen, xInv}` by `B`, a `SegSLP` realization
    bound (`P_segslp` bound `realize`), and logarithmic two-tier multiplicative depth
      `netMaxDDMul M delta netU ≤ c * log2Nat (n + u + 1) + K`,
    we obtain UNCONDITIONALLY:
    (1) Exact operational bisimulation with the Pure-`F+` `PAHomeo` reference net (same state & ALL `u` decisions!);
    (2) For EVERY wire `d` (node wire or port wire) in `netU`, exact `evalSegSLP` semantics, explicit
        polynomial `SegSLP` size `≤ polySize`, and explicit `DetPolyRAM(n + u)` single-eval cost `≤ perEvalCost`;
    (3) For EVERY active pair `(i, j)` in `netU`, exact `ANN`/`COMM` decision equality via `evalSegSLP`
        running in `≤ 3 * perEvalCost = DetPolyRAM(n + u)` RAM steps (and `u * 3 * perEvalCost` total)! -/
theorem theorem_operational_ls10_ddMul_implies_detPolyRAM
    (M : GlobalCompMeasure) (delta B n u c K maxR : Nat)
    (hid : M.mu PAHomeo.id ≤ B) (hxg : M.mu PAHomeo.xGen ≤ B) (hxi : M.mu PAHomeo.xInv ≤ B)
    (realize : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f ∧ G.size ≤ M.mu f ∧ G.maxReps ≤ maxR })
    (t : UTTerm) (withNfrc : Bool)
    (netU : LS10Net SymDag) (decs : List LS10Decision)
    (htrace :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val, (realize f).property.1⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs))
    (hh0 : netMaxHeight (ls10CompileNet (realizedSymWireOps (fun f => ⟨(realize f).val, (realize f).property.1⟩)) t withNfrc) ≤ 22 * n)
    (hdd : netMaxDDMul M delta netU ≤ c * log2Nat (n + u + 1) + K) :
    let polySize := (B + 22 * (n + u) * max 2 delta) *
      ((2 * M.c_comp) ^ K * (n + u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
    let perEvalCost := 4 * polySize * (log2Nat (maxR + 1) + 2) + 1
    -- (1) Exact operational bisimulation with Pure-`F+` `PAHomeo` reference trace!
    ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
    -- (2) Every node wire & every port wire in `netU` has exact `SegSLP` eval, `size ≤ polySize`, & `totalEvalSteps ≤ perEvalCost`!
    (∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      let G := (realize d.toPA).val
      G.toPA = d.toPA ∧
      (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
      G.size ≤ polySize ∧
      G.totalEvalSteps ≤ perEvalCost) ∧
    -- (3) Every active pair `(i, j)` in `netU` executes its `ANN`/`COMM` decision via `evalSegSLP`
    --     matching Pure-`F+` `PAHomeo` identically in `≤ 3 * perEvalCost` RAM steps!
    (∀ (i j : Nat) (ni nj : LS10Node SymDag) (mp : LS10Port) (w : SymDag),
      ls10LookupNode netU.nodes i = some ni →
      ls10LookupNode netU.nodes j = some nj →
      ls10LookupMate netU.mates (.nd i, 0) = some (mp, w) →
      let Gw := (realize w.toPA).val
      let Ga := (realize ni.wire.toPA).val
      let Gb := (realize nj.wire.toPA).val
      (evalSegSLP Gw (evalSegSLP Ga DyadPos.one) == evalSegSLP Gb DyadPos.one) =
      (w.toPA.evalPt (ni.wire.toPA.evalPt DyadPos.one) == nj.wire.toPA.evalPt DyadPos.one) ∧
      Gw.totalEvalSteps + Ga.totalEvalSteps + Gb.totalEvalSteps ≤ 3 * perEvalCost) := by
  dsimp only at htrace hh0 ⊢
  let rSimple : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f } := fun f => ⟨(realize f).val, (realize f).property.1⟩
  let ops := realizedSymWireOps rSimple
  let polySize := (B + 22 * (n + u) * max 2 delta) *
    ((2 * M.c_comp) ^ K * (n + u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
  let perEvalCost := 4 * polySize * (log2Nat (maxR + 1) + 2) + 1
  -- (1) Bisimulation directly from `theorem_ls10_wireHom_bisimulation` + `realizedSymWireHom` (ZERO `Classical.choice`!)
  have hbisim := theorem_ls10_wireHom_bisimulation ops paWireOps SymDag.toPA (realizedSymWireHom rSimple)
  have href : ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) := by
    rw [← hbisim.1 t withNfrc, ← hbisim.2.2 u (ls10CompileNet ops t withNfrc), htrace]; rfl
  -- (2) Height & base-atom bounds from `theorem_ls10_trace_height_and_atoms_bound` (ZERO `Classical.choice`!)
  have htr_inv := theorem_ls10_trace_height_and_atoms_bound (fun d x => evalSegSLP (rSimple d.toPA).val x)
  have hbase0 : netAllBaseAtoms (ls10CompileNet ops t withNfrc) := htr_inv.1 t withNfrc
  have hrun_inv := htr_inv.2.2 u (ls10CompileNet ops t withNfrc) netU decs hbase0 htrace
  have hH_le : netMaxHeight netU ≤ 22 * (n + u) := by
    have h1 := hrun_inv.1; dsimp only [ops, rSimple] at h1; rw [Nat.mul_add]; omega
  have hH_iff := (netMaxHeight_le_iff netU (22 * (n + u))).mp hH_le
  have hD_iff := (netMaxDDMul_le_iff M delta netU (c * log2Nat (n + u + 1) + K)).mp hdd
  have hwire : ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      let G := (realize d.toPA).val
      G.toPA = d.toPA ∧
      (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
      G.size ≤ polySize ∧
      G.totalEvalSteps ≤ perEvalCost := by
    intro d hd
    have hprops : d.height ≤ 22 * (n + u) ∧ d.allBaseAtoms ∧ d.ddMul M delta ≤ c * log2Nat (n + u + 1) + K := by
      rcases hd with ⟨nd, hnd, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨hH_iff.1 nd hnd, hrun_inv.2.1 nd hnd, hD_iff.1 nd hnd⟩
      · exact ⟨hH_iff.2 e he, hrun_inv.2.2 e he, hD_iff.2 e he⟩
    dsimp only
    let G := (realize d.toPA).val
    have hGpa : G.toPA = d.toPA := (realize d.toPA).property.1
    have hGsz : G.size ≤ M.mu d.toPA := (realize d.toPA).property.2.1
    have hGmr : G.maxReps ≤ maxR := (realize d.toPA).property.2.2
    have hat : d.toQuotDeriv.allAtomsBoundedG M B :=
      SymDag.allBaseAtoms_atomsBoundedG M B hid hxg hxi d hprops.2.1
    have hqt := theorem_two_tier_global_dd_mul_bound M delta B d.toQuotDeriv hat
    have hC_pos : 1 ≤ 2 * M.c_comp := by have := M.hc_pos; omega
    have hpow1 : (2 * M.c_comp) ^ (d.ddMul M delta) ≤ (2 * M.c_comp) ^ (c * log2Nat (n + u + 1) + K) :=
      Nat.pow_le_pow_right hC_pos hprops.2.2
    have hpow2 := pow_base_clog_add_const_le (2 * M.c_comp) c K (n + u)
    have hpref : B + d.height * max 2 delta ≤ B + 22 * (n + u) * max 2 delta :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (max 2 delta) hprops.1) B
    have hsz_poly : G.size ≤ polySize :=
      Nat.le_trans hGsz (Nat.le_trans hqt (Nat.mul_le_mul hpref (Nat.le_trans hpow1 hpow2)))
    have hev_cost := theorem_evalSegSLP_polyram_cost G
    have hlog_mr : log2Nat (G.maxReps + 1) + 2 ≤ log2Nat (maxR + 1) + 2 :=
      Nat.add_le_add_right (log2Nat_mono (Nat.add_le_add_right hGmr 1)) 2
    have hsteps : G.totalEvalSteps ≤ perEvalCost := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz_poly) hlog_mr
      dsimp only [perEvalCost]; omega
    exact ⟨hGpa, fun x => by rw [theorem_evalSegSLP_sound, hGpa], hsz_poly, hsteps⟩
  refine ⟨href, hwire, fun i j ni nj mp w hni hnj hmw => ?_⟩
  have h1 := hwire w (Or.inr ⟨((.nd i, 0), mp, w), mem_of_lookupMate hmw, rfl⟩)
  have h2 := hwire ni.wire (Or.inl ⟨ni, mem_of_lookupNode hni, rfl⟩)
  have h3 := hwire nj.wire (Or.inl ⟨nj, mem_of_lookupNode hnj, rfl⟩)
  dsimp only [perEvalCost, polySize] at h1 h2 h3 ⊢
  refine ⟨?_, by omega⟩
  rw [h2.2.1 DyadPos.one, h1.2.1 (ni.wire.toPA.evalPt DyadPos.one), h3.2.1 DyadPos.one]

/-- Headline Theorem 6 (`theorem_operational_ls10_symDag_detPolyRAM`):
    ZERO-oracle, ZERO-`maxR` direct executable `SymDag` (`compSegSLP_sym_auto` + `evalSegSLP`)
    operational capstone! Uses `theorem_symDag_maxReps_le_pow2_height` automatically to bound
    `log2Nat (d.evalDag.maxReps + 1) ≤ 22 * (n + u) + 1` with ZERO external `maxR` hypothesis! -/
theorem theorem_operational_ls10_symDag_detPolyRAM
    (M : GlobalCompMeasure) (delta B n u c K : Nat)
    (hid : M.mu PAHomeo.id ≤ B) (hxg : M.mu PAHomeo.xGen ≤ B) (hxi : M.mu PAHomeo.xInv ≤ B)
    (t : UTTerm) (withNfrc : Bool)
    (netU : LS10Net SymDag) (decs : List LS10Decision)
    (htrace : ls10Run symDagWireOps u (ls10CompileNet symDagWireOps t withNfrc) = some (netU, decs))
    (hh0 : netMaxHeight (ls10CompileNet symDagWireOps t withNfrc) ≤ 22 * n)
    (hdd : netMaxDDMul M delta netU ≤ c * log2Nat (n + u + 1) + K)
    (hsz_bound : ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      d.evalDag.size ≤ M.mu d.toPA) :
    let polySize := (B + 22 * (n + u) * max 2 delta) *
      ((2 * M.c_comp) ^ K * (n + u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
    let perEvalCost := 4 * polySize * (22 * (n + u) + 3) + 1
    ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
    (∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      d.evalDag.toPA = d.toPA ∧
      (∀ x : DyadPos, evalSegSLP d.evalDag x = d.toPA.evalPt x) ∧
      d.evalDag.size ≤ polySize ∧
      d.evalDag.totalEvalSteps ≤ perEvalCost) := by
  dsimp only
  let polySize := (B + 22 * (n + u) * max 2 delta) *
    ((2 * M.c_comp) ^ K * (n + u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
  let perEvalCost := 4 * polySize * (22 * (n + u) + 3) + 1
  have hbisim := theorem_ls10_symDag_bisimulation.1
  have href : ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) := by
    rw [← hbisim.1 t withNfrc, ← hbisim.2.2 u (ls10CompileNet symDagWireOps t withNfrc), htrace]; rfl
  have htr_inv := theorem_ls10_trace_height_and_atoms_bound (fun d x => evalSegSLP d.evalDag x)
  have hbase0 : netAllBaseAtoms (ls10CompileNet symDagWireOps t withNfrc) := htr_inv.1 t withNfrc
  have hrun_inv := htr_inv.2.2 u (ls10CompileNet symDagWireOps t withNfrc) netU decs hbase0 htrace
  have hH_le : netMaxHeight netU ≤ 22 * (n + u) := by have := hrun_inv.1; rw [Nat.mul_add]; omega
  have hH_iff := (netMaxHeight_le_iff netU (22 * (n + u))).mp hH_le
  have hD_iff := (netMaxDDMul_le_iff M delta netU (c * log2Nat (n + u + 1) + K)).mp hdd
  refine ⟨href, fun d hd => ?_⟩
  have hprops : d.height ≤ 22 * (n + u) ∧ d.allBaseAtoms ∧ d.ddMul M delta ≤ c * log2Nat (n + u + 1) + K := by
    rcases hd with ⟨nd, hnd, rfl⟩ | ⟨e, he, rfl⟩
    · exact ⟨hH_iff.1 nd hnd, hrun_inv.2.1 nd hnd, hD_iff.1 nd hnd⟩
    · exact ⟨hH_iff.2 e he, hrun_inv.2.2 e he, hD_iff.2 e he⟩
  have hsd := theorem_symDag_sound d
  have hmr := theorem_symDag_maxReps_le_pow2_height d hprops.2.1
  have hat := SymDag.allBaseAtoms_atomsBoundedG M B hid hxg hxi d hprops.2.1
  have hqt := theorem_two_tier_global_dd_mul_bound M delta B d.toQuotDeriv hat
  have hC_pos : 1 ≤ 2 * M.c_comp := by have := M.hc_pos; omega
  have hpow1 := Nat.pow_le_pow_right hC_pos hprops.2.2
  have hpow2 := pow_base_clog_add_const_le (2 * M.c_comp) c K (n + u)
  have hpref : B + d.height * max 2 delta ≤ B + 22 * (n + u) * max 2 delta :=
    Nat.add_le_add_left (Nat.mul_le_mul_right (max 2 delta) hprops.1) B
  have hsz_poly : d.evalDag.size ≤ polySize :=
    Nat.le_trans (hsz_bound d hd) (Nat.le_trans hqt (Nat.mul_le_mul hpref (Nat.le_trans hpow1 hpow2)))
  have hev_cost := theorem_evalSegSLP_polyram_cost d.evalDag
  have hlog_mr : log2Nat (d.evalDag.maxReps + 1) + 2 ≤ 22 * (n + u) + 3 := by omega
  have hsteps : d.evalDag.totalEvalSteps ≤ perEvalCost := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz_poly) hlog_mr
    dsimp only [perEvalCost]; omega
  exact ⟨hsd.1, hsd.2, hsz_poly, hsteps⟩

-- =============================================================================
-- 5E. Pure-Kernel Executable Compiler Verification (`by decide`, pure kernel reduction!)
-- =============================================================================

def utI : UTTerm := .lam (.var 0)
def utK : UTTerm := .lam (.lam (.var 1))
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utAppDI : UTTerm := .app utD utI
def utAppKII : UTTerm := .app (.app utK utI) utI
def utAppII : UTTerm := .app utI utI

/-- Kernel-computable summary of executing our `SymDag` (`SegSLP`) compiler vs `PAHomeo` reference! -/
def runSymDagSummary (t : UTTerm) (withNfrc : Bool) (steps : Nat) :
    Option (Nat × List LS10RuleClass × Bool) :=
  match ls10Run symDagWireOps steps (ls10CompileNet symDagWireOps t withNfrc),
        ls10Run paWireOps steps (ls10CompileNet paWireOps t withNfrc) with
  | some (nSym, dSym), some (nRef, dRef) =>
    some (nSym.nodes.length, dSym.map (·.ruleClass),
          nSym.todo.isEmpty && nRef.todo.isEmpty && (dSym == dRef) &&
          (nSym.nodes.map (fun nd => (nd.id, nd.tag, nd.wire.evalDag.toPA.segs)) ==
           nRef.nodes.map (fun nd => (nd.id, nd.tag, nd.wire.segs))))
  | _, _ => none

/-- Kernel-computable summary of executing our `CompiledWire` (incremental cached `SegSLP`) compiler
    vs `PAHomeo` reference! -/
def runCompiledSummary (t : UTTerm) (withNfrc : Bool) (steps : Nat) :
    Option (Nat × List LS10RuleClass × Bool) :=
  match ls10Run compiledWireOps steps (ls10CompileNet compiledWireOps t withNfrc),
        ls10Run paWireOps steps (ls10CompileNet paWireOps t withNfrc) with
  | some (nCmp, dCmp), some (nRef, dRef) =>
    some (nCmp.nodes.length, dCmp.map (·.ruleClass),
          nCmp.todo.isEmpty && nRef.todo.isEmpty && (dCmp == dRef) &&
          (nCmp.nodes.map (fun nd => (nd.id, nd.tag, nd.wire.slp.toPA.segs)) ==
           nRef.nodes.map (fun nd => (nd.id, nd.tag, nd.wire.segs))))
  | _, _ => none

/-- Headline Theorem 7 (`theorem_ls10_symDag_kernel_witnesses`):
    Pure-kernel `by decide` (pure kernel reduction, zero compiler-trust axioms!) execution of BOTH
    `symDagWireOps` AND incremental `compiledWireOps` (`SegSLP` + `.affineRepeat`) on closed UTLC
    terms exercising `BetaLe`, `BetaGt`, `Era`, `DupLam`, `DupAnn`, `LamNfrc`, `NfrcAnn`, verifying
    exact halting normal forms and 100% identical decision & node-wire traces against Pure-`F+` `PAHomeo`! -/
theorem theorem_ls10_symDag_kernel_witnesses :
    utAppDI.isClosed = true ∧
    utAppKII.isClosed = true ∧
    utAppII.isClosed = true ∧
    (∃ rules, runSymDagSummary utAppDI false 4 = some (1, rules, true) ∧
      LS10RuleClass.betaLe ∈ rules ∧ LS10RuleClass.betaGt ∈ rules ∧
      LS10RuleClass.dupLam ∈ rules ∧ LS10RuleClass.dupAnn ∈ rules) ∧
    (∃ rules, runSymDagSummary utAppKII false 4 = some (1, rules, true) ∧
      LS10RuleClass.betaLe ∈ rules ∧ LS10RuleClass.era ∈ rules) ∧
    (∃ rules, runCompiledSummary utAppII true 3 = some (1, rules, true) ∧
      LS10RuleClass.betaLe ∈ rules ∧
      LS10RuleClass.lamNfrc ∈ rules ∧ LS10RuleClass.nfrcAnn ∈ rules) := by
  refine ⟨by decide, by decide, by decide,
          ⟨[.betaLe, .dupLam, .betaGt, .dupAnn], by decide, by decide, by decide, by decide, by decide⟩,
          ⟨[.betaLe, .betaLe, .era, .era], by decide, by decide, by decide⟩,
          ⟨[.betaLe, .lamNfrc, .nfrcAnn], by decide, by decide, by decide, by decide⟩⟩

-- =============================================================================
-- 5F. Grand Track 53B Master Capstone Theorem
-- =============================================================================

/-- Grand Master Capstone for Track 53B (`s8s10-cdd101`):
    Bundles exact operational 10-tag `LS10 -> SymDag` (`SegSLP` + `.affineRepeat`) bisimulation,
    complete rule-by-rule `ddMul` accounting across all 25 active pairs, linear trace height &
    automatic `maxReps ≤ 2^height` bounds, ZERO-`Classical.choice` operational `DetPolyRAM(n + u)`
    capstone, zero-oracle `SymDag` `DetPolyRAM` corollary, and pure-kernel execution witnesses! -/
theorem track53b_operational_ddmul_segslp_master :
    -- (1) Exact operational bisimulation of `SymDag` & `CompiledWire` compilers vs Pure-`F+` `PAHomeo`
    ((∀ (t : UTTerm) (withNfrc : Bool),
        (ls10CompileNet symDagWireOps t withNfrc).mapW SymDag.toPA = ls10CompileNet paWireOps t withNfrc) ∧
     (∀ (net : LS10Net SymDag),
        (ls10Step symDagWireOps net).map (fun (n', d) => (n'.mapW SymDag.toPA, d)) =
        ls10Step paWireOps (net.mapW SymDag.toPA)) ∧
     (∀ (k : Nat) (net : LS10Net SymDag),
        (ls10Run symDagWireOps k net).map (fun (n', ds) => (n'.mapW SymDag.toPA, ds)) =
        ls10Run paWireOps k (net.mapW SymDag.toPA))) ∧
    -- (2) Complete rule-by-rule `ddMul` accounting across all 25 active pairs
    (∀ (M : GlobalCompMeasure) (delta : Nat) (ev : SymDag → DyadPos → DyadPos),
      (∀ d : SymDag, d.invSmart.ddMul M delta = d.ddMul M delta) ∧
      (∀ d : SymDag, d.liftSmart.ddMul M delta = d.ddMul M delta) ∧
      (∀ d1 d2 : SymDag, (SymDag.compSmart d1 d2).ddMul M delta =
        max (d1.ddMul M delta) (d2.ddMul M delta) + (if isSuperDeltaOverlap M delta d1 d2 then 1 else 0)) ∧
      (∀ (net net' : LS10Net SymDag) (i j : Nat) (rest : List (Nat × Nat)) (dec : LS10Decision),
        MatesWellFormed net.mates →
        (∀ m ∈ net.mates, isSkPort m.1 = false ∧ isSkPort m.2.1 = false) →
        ls10FirePair (symDagOpsWithEval ev) net i j rest = some (net', dec) →
        netMaxDDMul M delta net' ≤ netMaxDDMul M delta net + ls10StepSuperDelta M delta ev net i j ∧
        (dec.ruleClass = .era → netMaxDDMul M delta net' ≤ netMaxDDMul M delta net) ∧
        (dec.ruleClass = .lappPush → netMaxDDMul M delta net' ≤ netMaxDDMul M delta net) ∧
        (dec.ruleClass = .dupComm → netMaxDDMul M delta net' ≤ netMaxDDMul M delta net + 1))) ∧
    -- (3) Unconditional trace height bound (`+22` per step) & automatic `maxReps ≤ 2^height`
    ((∀ (ev : SymDag → DyadPos → DyadPos) (u : Nat) (net0 netU : LS10Net SymDag) (decs : List LS10Decision),
        netAllBaseAtoms net0 →
        ls10Run (symDagOpsWithEval ev) u net0 = some (netU, decs) →
        netMaxHeight netU ≤ netMaxHeight net0 + 22 * u ∧ netAllBaseAtoms netU) ∧
     (∀ d : SymDag, d.allBaseAtoms →
        d.evalDag.maxReps ≤ 2 ^ d.height ∧ log2Nat (d.evalDag.maxReps + 1) ≤ d.height + 1)) ∧
    -- (4) Concrete operational `LS10` trace + `ddMul ≤ c log(n+u+1) + K` ⇒ `DetPolyRAM(n + u)`
    (∀ (M : GlobalCompMeasure) (delta B n u c K maxR : Nat),
      M.mu PAHomeo.id ≤ B → M.mu PAHomeo.xGen ≤ B → M.mu PAHomeo.xInv ≤ B →
      ∀ (realize : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f ∧ G.size ≤ M.mu f ∧ G.maxReps ≤ maxR })
        (t : UTTerm) (withNfrc : Bool) (netU : LS10Net SymDag) (decs : List LS10Decision),
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val, (realize f).property.1⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs) →
      netMaxHeight (ls10CompileNet ops t withNfrc) ≤ 22 * n →
      netMaxDDMul M delta netU ≤ c * log2Nat (n + u + 1) + K →
      let polySize := (B + 22 * (n + u) * max 2 delta) *
        ((2 * M.c_comp) ^ K * (n + u + 1) ^ (c * (log2Nat (2 * M.c_comp) + 1)))
      let perEvalCost := 4 * polySize * (log2Nat (maxR + 1) + 2) + 1
      ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
      (∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
        (realize d.toPA).val.size ≤ polySize ∧ (realize d.toPA).val.totalEvalSteps ≤ perEvalCost)) := by
  refine ⟨theorem_ls10_symDag_bisimulation.1,
          fun M delta ev => ?_,
          ⟨fun ev => (theorem_ls10_trace_height_and_atoms_bound ev).2.2, theorem_symDag_maxReps_le_pow2_height⟩,
          fun M delta B n u c K maxR hid hxg hxi realize t withNfrc netU decs htr hh0 hdd => ?_⟩
  · have ha := theorem_ls10_rules_ddMul_accounting M delta ev
    exact ⟨ha.1.2.2.2.1, ha.1.2.2.2.2.1, ha.2.1, ha.2.2⟩
  · have hcap := theorem_operational_ls10_ddMul_implies_detPolyRAM M delta B n u c K maxR
      hid hxg hxi realize t withNfrc netU decs htr hh0 hdd
    exact ⟨hcap.1, fun d hd => ⟨(hcap.2.1 d hd).2.2.1, (hcap.2.1 d hd).2.2.2⟩⟩

-- =============================================================================
-- PART 6 (TRACK 54B): HIERARCHICAL `HierSegSLP` SPLICE-PRESERVING `.affineRepeat`,
-- UNCONDITIONAL `P_raw` SUBADDITIVITY, STRAHLER DEPTH `ddStrahler` CAPSTONE,
-- AND PURE-KERNEL TWO-LARGE-`[F, F]` WITNESS CERTIFICATION
-- =============================================================================

-- =============================================================================
-- 6A. Splice-Preserving `.affineRepeat` & Formal `HierSegSLP` Algebra (`[propext, Quot.sound]`)
-- =============================================================================

theorem expandAffineRepeatAux_zero_offset (base : List Seg) (j n : Nat) :
    expandAffineRepeatAux base 0 0 j n = expandAffineRepeatAux base 0 0 0 n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    unfold expandAffineRepeatAux
    simp only [Int.mul_zero, shiftSegs_zero]
    rw [ih (j + 1), ih 1]

/-- Pure-periodic splice into `R^k` replacing copy `i < k` with bump `G_B` (`R^i · B · R^{k-i-1}`).
    Reuses `G_R.root` for BOTH prefix and suffix repeats, adding EXACTLY `G_B.size + 4` new DAG nodes! -/
def SegSLP.splicePeriodic (G_R G_B : SegSLP) (k i : Nat) (_hi : i < k) : SegSLP :=
  let rSz := G_R.rules.length
  let bSz := G_B.rules.length
  let base := rSz + bSz
  let pref := G_R.rules ++ G_B.rules.map (SegRule.shiftIdx rSz)
  let extra : List SegRule := [
    .repeat G_R.root i,
    .repeat G_R.root (k - i - 1),
    .cat base (rSz + G_B.root),
    .cat (base + 2) (base + 1)
  ]
  { rules := pref ++ extra
    wf := by
      have hwfP : SegRulesWF pref := segRulesWF_append_shifted G_R.wf G_B.wf
      have hlenP : pref.length = base := by simp [pref, base, rSz, bSz]
      refine segRulesWF_append_extra hwfP (fun j hj => ?_)
      rw [hlenP]
      have hRr := G_R.hroot
      have hBr := G_B.hroot
      match j with
      | 0 => simp only [extra, List.getElem_cons_zero, SegRule.wf]; omega
      | 1 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; omega
      | 2 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; exact ⟨by omega, by omega⟩
      | 3 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; exact ⟨by omega, by omega⟩
      | j + 4 => exact False.elim (by simp only [extra, List.length_cons, List.length_nil] at hj; omega)
    root := base + 3
    hroot := by simp only [pref, extra, List.length_append, List.length_map, List.length_cons, List.length_nil, base, rSz, bSz]; omega }

/-- Pure-periodic insert-splice into `R^k` between copy `i` and copy `i + 1` (`R^i · B · R^{k-i}`).
    Adds EXACTLY `G_B.size + 4` new DAG nodes over `G_R`! -/
def SegSLP.spliceInsertPeriodic (G_R G_B : SegSLP) (k i : Nat) (_hi : i ≤ k) : SegSLP :=
  let rSz := G_R.rules.length
  let bSz := G_B.rules.length
  let base := rSz + bSz
  let pref := G_R.rules ++ G_B.rules.map (SegRule.shiftIdx rSz)
  let extra : List SegRule := [
    .repeat G_R.root i,
    .repeat G_R.root (k - i),
    .cat base (rSz + G_B.root),
    .cat (base + 2) (base + 1)
  ]
  { rules := pref ++ extra
    wf := by
      have hwfP : SegRulesWF pref := segRulesWF_append_shifted G_R.wf G_B.wf
      have hlenP : pref.length = base := by simp [pref, base, rSz, bSz]
      refine segRulesWF_append_extra hwfP (fun j hj => ?_)
      rw [hlenP]
      have hRr := G_R.hroot
      have hBr := G_B.hroot
      match j with
      | 0 => simp only [extra, List.getElem_cons_zero, SegRule.wf]; omega
      | 1 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; omega
      | 2 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; exact ⟨by omega, by omega⟩
      | 3 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; exact ⟨by omega, by omega⟩
      | j + 4 => exact False.elim (by simp only [extra, List.length_cons, List.length_nil] at hj; omega)
    root := base + 3
    hroot := by simp only [pref, extra, List.length_append, List.length_map, List.length_cons, List.length_nil, base, rSz, bSz]; omega }

/-- General affine-repeat splice into `R^{a,b,k}` replacing copy `i < k` with `G_B`:
    semantics = `R^{a,b,i} · G_B · shift((i+1)a, (i+1)b, R^{a,b,k-i-1})`.
    Reuses `G_R.root` for BOTH prefix and suffix repeats, adding EXACTLY `G_B.size + 5` new DAG nodes! -/
def SegSLP.spliceAffineRepeat (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (_hi : i < k) : SegSLP :=
  let rSz := G_R.rules.length
  let bSz := G_B.rules.length
  let base := rSz + bSz
  let pref := G_R.rules ++ G_B.rules.map (SegRule.shiftIdx rSz)
  let extra : List SegRule := [
    .affineRepeat G_R.root a b i,
    .affineRepeat G_R.root a b (k - i - 1),
    .shift (base + 1) (((i + 1 : Nat) : Int) * a) (((i + 1 : Nat) : Int) * b),
    .cat base (rSz + G_B.root),
    .cat (base + 3) (base + 2)
  ]
  { rules := pref ++ extra
    wf := by
      have hwfP : SegRulesWF pref := segRulesWF_append_shifted G_R.wf G_B.wf
      have hlenP : pref.length = base := by simp [pref, base, rSz, bSz]
      refine segRulesWF_append_extra hwfP (fun j hj => ?_)
      rw [hlenP]
      have hRr := G_R.hroot
      have hBr := G_B.hroot
      match j with
      | 0 => simp only [extra, List.getElem_cons_zero, SegRule.wf]; omega
      | 1 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; omega
      | 2 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; omega
      | 3 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; exact ⟨by omega, by omega⟩
      | 4 => simp only [extra, List.getElem_cons_succ, List.getElem_cons_zero, SegRule.wf]; exact ⟨by omega, by omega⟩
      | j + 5 => exact False.elim (by simp only [extra, List.length_cons, List.length_nil] at hj; omega)
    root := base + 4
    hroot := by simp only [pref, extra, List.length_append, List.length_map, List.length_cons, List.length_nil, base, rSz, bSz]; omega }

theorem SegSLP.splicePeriodic_size (G_R G_B : SegSLP) (k i : Nat) (hi : i < k) :
    (G_R.splicePeriodic G_B k i hi).size = G_R.size + G_B.size + 4 := by
  simp [SegSLP.splicePeriodic, SegSLP.size]; omega

theorem SegSLP.spliceInsertPeriodic_size (G_R G_B : SegSLP) (k i : Nat) (hi : i ≤ k) :
    (G_R.spliceInsertPeriodic G_B k i hi).size = G_R.size + G_B.size + 4 := by
  simp [SegSLP.spliceInsertPeriodic, SegSLP.size]; omega

theorem SegSLP.spliceAffineRepeat_size (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (hi : i < k) :
    (G_R.spliceAffineRepeat G_B a b k i hi).size = G_R.size + G_B.size + 5 := by
  simp [SegSLP.spliceAffineRepeat, SegSLP.size]; omega

theorem SegSLP.splicePeriodic_maxReps (G_R G_B : SegSLP) (k i : Nat) (hi : i < k) :
    (G_R.splicePeriodic G_B k i hi).maxReps ≤ max (max G_R.maxReps G_B.maxReps) k := by
  unfold SegSLP.splicePeriodic SegSLP.maxReps
  dsimp only
  rw [foldl_max_append_one, foldl_max_append_one, foldl_max_map_shiftIdx]
  simp only [List.foldl_cons, List.foldl_nil, SegRule.repsOf]
  omega

theorem SegSLP.spliceAffineRepeat_maxReps (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (hi : i < k) :
    (G_R.spliceAffineRepeat G_B a b k i hi).maxReps ≤ max (max G_R.maxReps G_B.maxReps) k := by
  unfold SegSLP.spliceAffineRepeat SegSLP.maxReps
  dsimp only
  rw [foldl_max_append_one, foldl_max_append_one, foldl_max_map_shiftIdx]
  simp only [List.foldl_cons, List.foldl_nil, SegRule.repsOf]
  omega

theorem SegSLP.splicePeriodic_expand (G_R G_B : SegSLP) (k i : Nat) (hi : i < k) :
    (G_R.splicePeriodic G_B k i hi).expand =
    (expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand) ++
      expandAffineRepeatAux G_R.expand 0 0 0 (k - i - 1) := by
  let S := G_R.splicePeriodic G_B k i hi
  let rSz := G_R.rules.length
  let bSz := G_B.rules.length
  let base := rSz + bSz
  let pref := G_R.rules ++ G_B.rules.map (SegRule.shiftIdx rSz)
  let extra : List SegRule := [
    .repeat G_R.root i,
    .repeat G_R.root (k - i - 1),
    .cat base (rSz + G_B.root),
    .cat (base + 2) (base + 1)
  ]
  have hwfP : SegRulesWF pref := segRulesWF_append_shifted G_R.wf G_B.wf
  have hlenP : pref.length = base := by simp [pref, base, rSz, bSz]
  have hwfS : SegRulesWF (pref ++ extra) := S.wf
  have hExpR : expandRule (pref ++ extra) G_R.root = G_R.expand := by
    have hlt1 : G_R.root < pref.length := by rw [hlenP]; have := G_R.hroot; omega
    rw [expandRule_append_prefix hwfP extra G_R.root hlt1]
    exact expandRule_append_prefix G_R.wf _ G_R.root G_R.hroot
  have hExpB : expandRule (pref ++ extra) (rSz + G_B.root) = G_B.expand := by
    have hlt1 : rSz + G_B.root < pref.length := by rw [hlenP]; have := G_B.hroot; omega
    rw [expandRule_append_prefix hwfP extra (rSz + G_B.root) hlt1]
    exact expandRule_append_shifted_right G_R.wf G_B.wf G_B.root G_B.hroot
  have hget : ∀ (off : Nat) (hoff : off < extra.length),
      (pref ++ extra)[base + off]? = some (extra[off]'hoff) := by
    intro off hoff
    have hlt : base + off < (pref ++ extra).length := by rw [List.length_append, hlenP]; omega
    rw [List.getElem?_eq_getElem hlt, List.getElem_append_right (by omega)]
    simp [hlenP]
  have h0 : expandRule (pref ++ extra) base = expandAffineRepeatAux G_R.expand 0 0 0 i := by
    have hg : (pref ++ extra)[base]? = some (.repeat G_R.root i) := by simpa [extra] using hget 0 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; exact congrArg (fun x => expandAffineRepeatAux x 0 0 0 i) hExpR
  have h1 : expandRule (pref ++ extra) (base + 1) = expandAffineRepeatAux G_R.expand 0 0 0 (k - i - 1) := by
    have hg : (pref ++ extra)[base + 1]? = some (.repeat G_R.root (k - i - 1)) := by simpa [extra] using hget 1 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; exact congrArg (fun x => expandAffineRepeatAux x 0 0 0 (k - i - 1)) hExpR
  have h2 : expandRule (pref ++ extra) (base + 2) = expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand := by
    have hg : (pref ++ extra)[base + 2]? = some (.cat base (rSz + G_B.root)) := by simpa [extra] using hget 2 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h0, hExpB]
  have h3 : expandRule (pref ++ extra) (base + 3) =
      (expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand) ++
        expandAffineRepeatAux G_R.expand 0 0 0 (k - i - 1) := by
    have hg : (pref ++ extra)[base + 3]? = some (.cat (base + 2) (base + 1)) := by simpa [extra] using hget 3 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h2, h1]
  exact h3

theorem SegSLP.spliceInsertPeriodic_expand (G_R G_B : SegSLP) (k i : Nat) (hi : i ≤ k) :
    (G_R.spliceInsertPeriodic G_B k i hi).expand =
    (expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand) ++
      expandAffineRepeatAux G_R.expand 0 0 0 (k - i) := by
  let S := G_R.spliceInsertPeriodic G_B k i hi
  let rSz := G_R.rules.length
  let bSz := G_B.rules.length
  let base := rSz + bSz
  let pref := G_R.rules ++ G_B.rules.map (SegRule.shiftIdx rSz)
  let extra : List SegRule := [
    .repeat G_R.root i,
    .repeat G_R.root (k - i),
    .cat base (rSz + G_B.root),
    .cat (base + 2) (base + 1)
  ]
  have hwfP : SegRulesWF pref := segRulesWF_append_shifted G_R.wf G_B.wf
  have hlenP : pref.length = base := by simp [pref, base, rSz, bSz]
  have hwfS : SegRulesWF (pref ++ extra) := S.wf
  have hExpR : expandRule (pref ++ extra) G_R.root = G_R.expand := by
    have hlt1 : G_R.root < pref.length := by rw [hlenP]; have := G_R.hroot; omega
    rw [expandRule_append_prefix hwfP extra G_R.root hlt1]
    exact expandRule_append_prefix G_R.wf _ G_R.root G_R.hroot
  have hExpB : expandRule (pref ++ extra) (rSz + G_B.root) = G_B.expand := by
    have hlt1 : rSz + G_B.root < pref.length := by rw [hlenP]; have := G_B.hroot; omega
    rw [expandRule_append_prefix hwfP extra (rSz + G_B.root) hlt1]
    exact expandRule_append_shifted_right G_R.wf G_B.wf G_B.root G_B.hroot
  have hget : ∀ (off : Nat) (hoff : off < extra.length),
      (pref ++ extra)[base + off]? = some (extra[off]'hoff) := by
    intro off hoff
    have hlt : base + off < (pref ++ extra).length := by rw [List.length_append, hlenP]; omega
    rw [List.getElem?_eq_getElem hlt, List.getElem_append_right (by omega)]
    simp [hlenP]
  have h0 : expandRule (pref ++ extra) base = expandAffineRepeatAux G_R.expand 0 0 0 i := by
    have hg : (pref ++ extra)[base]? = some (.repeat G_R.root i) := by simpa [extra] using hget 0 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; exact congrArg (fun x => expandAffineRepeatAux x 0 0 0 i) hExpR
  have h1 : expandRule (pref ++ extra) (base + 1) = expandAffineRepeatAux G_R.expand 0 0 0 (k - i) := by
    have hg : (pref ++ extra)[base + 1]? = some (.repeat G_R.root (k - i)) := by simpa [extra] using hget 1 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; exact congrArg (fun x => expandAffineRepeatAux x 0 0 0 (k - i)) hExpR
  have h2 : expandRule (pref ++ extra) (base + 2) = expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand := by
    have hg : (pref ++ extra)[base + 2]? = some (.cat base (rSz + G_B.root)) := by simpa [extra] using hget 2 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h0, hExpB]
  have h3 : expandRule (pref ++ extra) (base + 3) =
      (expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand) ++
        expandAffineRepeatAux G_R.expand 0 0 0 (k - i) := by
    have hg : (pref ++ extra)[base + 3]? = some (.cat (base + 2) (base + 1)) := by simpa [extra] using hget 3 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h2, h1]
  exact h3

theorem SegSLP.spliceAffineRepeat_expand (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (hi : i < k) :
    (G_R.spliceAffineRepeat G_B a b k i hi).expand =
    (expandAffineRepeatAux G_R.expand a b 0 i ++ G_B.expand) ++
      expandAffineRepeatAux G_R.expand a b (i + 1) (k - i - 1) := by
  let S := G_R.spliceAffineRepeat G_B a b k i hi
  let rSz := G_R.rules.length
  let bSz := G_B.rules.length
  let base := rSz + bSz
  let pref := G_R.rules ++ G_B.rules.map (SegRule.shiftIdx rSz)
  let extra : List SegRule := [
    .affineRepeat G_R.root a b i,
    .affineRepeat G_R.root a b (k - i - 1),
    .shift (base + 1) (((i + 1 : Nat) : Int) * a) (((i + 1 : Nat) : Int) * b),
    .cat base (rSz + G_B.root),
    .cat (base + 3) (base + 2)
  ]
  have hwfP : SegRulesWF pref := segRulesWF_append_shifted G_R.wf G_B.wf
  have hlenP : pref.length = base := by simp [pref, base, rSz, bSz]
  have hwfS : SegRulesWF (pref ++ extra) := S.wf
  have hExpR : expandRule (pref ++ extra) G_R.root = G_R.expand := by
    have hlt1 : G_R.root < pref.length := by rw [hlenP]; have := G_R.hroot; omega
    rw [expandRule_append_prefix hwfP extra G_R.root hlt1]
    exact expandRule_append_prefix G_R.wf _ G_R.root G_R.hroot
  have hExpB : expandRule (pref ++ extra) (rSz + G_B.root) = G_B.expand := by
    have hlt1 : rSz + G_B.root < pref.length := by rw [hlenP]; have := G_B.hroot; omega
    rw [expandRule_append_prefix hwfP extra (rSz + G_B.root) hlt1]
    exact expandRule_append_shifted_right G_R.wf G_B.wf G_B.root G_B.hroot
  have hget : ∀ (off : Nat) (hoff : off < extra.length),
      (pref ++ extra)[base + off]? = some (extra[off]'hoff) := by
    intro off hoff
    have hlt : base + off < (pref ++ extra).length := by rw [List.length_append, hlenP]; omega
    rw [List.getElem?_eq_getElem hlt, List.getElem_append_right (by omega)]
    simp [hlenP]
  have h0 : expandRule (pref ++ extra) base = expandAffineRepeatAux G_R.expand a b 0 i := by
    have hg : (pref ++ extra)[base]? = some (.affineRepeat G_R.root a b i) := by simpa [extra] using hget 0 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; exact congrArg (fun x => expandAffineRepeatAux x a b 0 i) hExpR
  have h1 : expandRule (pref ++ extra) (base + 1) = expandAffineRepeatAux G_R.expand a b 0 (k - i - 1) := by
    have hg : (pref ++ extra)[base + 1]? = some (.affineRepeat G_R.root a b (k - i - 1)) := by simpa [extra] using hget 1 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; exact congrArg (fun x => expandAffineRepeatAux x a b 0 (k - i - 1)) hExpR
  have h2 : expandRule (pref ++ extra) (base + 2) =
      expandAffineRepeatAux G_R.expand a b (i + 1) (k - i - 1) := by
    have hg : (pref ++ extra)[base + 2]? = some (.shift (base + 1) (((i + 1 : Nat) : Int) * a) (((i + 1 : Nat) : Int) * b)) := by
      simpa [extra] using hget 2 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h1]
    have hoff := shiftSegs_expandAffineRepeatAux_offset G_R.expand a b (i + 1) 0 (k - i - 1)
    simpa [Nat.add_zero] using hoff
  have h3 : expandRule (pref ++ extra) (base + 3) = expandAffineRepeatAux G_R.expand a b 0 i ++ G_B.expand := by
    have hg : (pref ++ extra)[base + 3]? = some (.cat base (rSz + G_B.root)) := by simpa [extra] using hget 3 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h0, hExpB]
  have h4 : expandRule (pref ++ extra) (base + 4) =
      (expandAffineRepeatAux G_R.expand a b 0 i ++ G_B.expand) ++
        expandAffineRepeatAux G_R.expand a b (i + 1) (k - i - 1) := by
    have hg : (pref ++ extra)[base + 4]? = some (.cat (base + 3) (base + 2)) := by simpa [extra] using hget 4 (by simp [extra])
    rw [expandRule_eq_of_getElem? hwfS hg]; dsimp only; rw [h3, h2]
  exact h4

theorem SegSLP.spliceAffineRepeat_noop_recovery (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (hi : i < k)
    (hB : G_B.expand = shiftSegs ((i : Int) * a) ((i : Int) * b) G_R.expand) :
    (G_R.spliceAffineRepeat G_B a b k i hi).expand = expandAffineRepeatAux G_R.expand a b 0 k := by
  rw [SegSLP.spliceAffineRepeat_expand, hB]
  have hk : k = i + (1 + (k - i - 1)) := by omega
  conv => rhs; rw [hk, expandAffineRepeatAux_split, expandAffineRepeatAux_split]
  simp only [Nat.zero_add, List.append_assoc]
  congr 1
  simp only [expandAffineRepeatAux, List.append_nil]

theorem SegSLP.splicePeriodic_noop_recovery (G_R : SegSLP) (k i : Nat) (hi : i < k) :
    (G_R.splicePeriodic G_R k i hi).expand = expandAffineRepeatAux G_R.expand 0 0 0 k := by
  rw [SegSLP.splicePeriodic_expand]
  have hk : k = i + (1 + (k - i - 1)) := by omega
  conv => rhs; rw [hk, expandAffineRepeatAux_split, expandAffineRepeatAux_split]
  simp only [Nat.zero_add, List.append_assoc]
  congr 1
  simp only [expandAffineRepeatAux, Int.mul_zero, shiftSegs_zero, List.append_nil]
  rw [expandAffineRepeatAux_zero_offset G_R.expand (i + 1)]

/-- Constructive `SegSLP` combinators for hierarchical `HierSegSLP` compilation (ZERO `Classical.choice`!). -/
def SegSLP.singleSLP (s : Seg) : SegSLP where
  rules := [.single s]
  wf := fun i hi => by
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this; trivial
  root := 0
  hroot := by simp

def SegSLP.shiftSLP (G : SegSLP) (da db : Int) : SegSLP :=
  let n := G.rules.length
  { rules := G.rules ++ [.shift G.root da db]
    wf := by
      refine segRulesWF_append_extra G.wf (fun j hj => ?_)
      match j with
      | 0 => simp only [List.getElem_cons_zero, SegRule.wf]; have := G.hroot; omega
      | j + 1 => exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hj))
    root := n
    hroot := by simp [n] }

def SegSLP.catSLP (G1 G2 : SegSLP) : SegSLP :=
  let n1 := G1.rules.length
  let n2 := G2.rules.length
  let pref := G1.rules ++ G2.rules.map (SegRule.shiftIdx n1)
  { rules := pref ++ [.cat G1.root (n1 + G2.root)]
    wf := by
      have hwfP : SegRulesWF pref := segRulesWF_append_shifted G1.wf G2.wf
      have hlenP : pref.length = n1 + n2 := by simp [pref, n1, n2]
      refine segRulesWF_append_extra hwfP (fun j hj => ?_)
      rw [hlenP]
      match j with
      | 0 => simp only [List.getElem_cons_zero, SegRule.wf]; have := G1.hroot; have := G2.hroot; exact ⟨by omega, by omega⟩
      | j + 1 => exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hj))
    root := n1 + n2
    hroot := by simp [pref, n1, n2] }

def SegSLP.affineRepeatSLP (G : SegSLP) (a b : Int) (reps : Nat) : SegSLP :=
  let n := G.rules.length
  { rules := G.rules ++ [.affineRepeat G.root a b reps]
    wf := by
      refine segRulesWF_append_extra G.wf (fun j hj => ?_)
      match j with
      | 0 => simp only [List.getElem_cons_zero, SegRule.wf]; have := G.hroot; omega
      | j + 1 => exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hj))
    root := n
    hroot := by simp [n] }

theorem SegSLP.shiftSLP_expand (G : SegSLP) (da db : Int) :
    (G.shiftSLP da db).expand = shiftSegs da db G.expand := by
  let S := G.shiftSLP da db
  have hget : S.rules[G.rules.length]? = some (.shift G.root da db) := by
    simp [S, SegSLP.shiftSLP]
  change expandRule S.rules G.rules.length = shiftSegs da db G.expand
  rw [expandRule_eq_of_getElem? S.wf hget]; dsimp only
  exact congrArg (shiftSegs da db) (expandRule_append_prefix G.wf _ G.root G.hroot)

theorem SegSLP.catSLP_expand (G1 G2 : SegSLP) :
    (G1.catSLP G2).expand = G1.expand ++ G2.expand := by
  let S := G1.catSLP G2
  let n1 := G1.rules.length
  let n2 := G2.rules.length
  let pref := G1.rules ++ G2.rules.map (SegRule.shiftIdx n1)
  let extra : List SegRule := [.cat G1.root (n1 + G2.root)]
  have hwfP : SegRulesWF pref := segRulesWF_append_shifted G1.wf G2.wf
  have hlenP : pref.length = n1 + n2 := by simp [pref, n1, n2]
  have hwfS : SegRulesWF (pref ++ extra) := S.wf
  have hget : (pref ++ extra)[n1 + n2]? = some (.cat G1.root (n1 + G2.root)) := by
    have hlt : n1 + n2 < (pref ++ extra).length := by simp [pref, extra, n1, n2]
    rw [List.getElem?_eq_getElem hlt, List.getElem_append_right (by omega)]
    simp [hlenP, extra]
  change expandRule (pref ++ extra) (n1 + n2) = G1.expand ++ G2.expand
  rw [expandRule_eq_of_getElem? hwfS hget]; dsimp only
  have h1 : expandRule (pref ++ extra) G1.root = G1.expand := by
    have hlt : G1.root < pref.length := by rw [hlenP]; have := G1.hroot; omega
    rw [expandRule_append_prefix hwfP extra G1.root hlt]
    exact expandRule_append_prefix G1.wf _ G1.root G1.hroot
  have h2 : expandRule (pref ++ extra) (n1 + G2.root) = G2.expand := by
    have hlt : n1 + G2.root < pref.length := by rw [hlenP]; have := G2.hroot; omega
    rw [expandRule_append_prefix hwfP extra (n1 + G2.root) hlt]
    exact expandRule_append_shifted_right G1.wf G2.wf G2.root G2.hroot
  rw [h1, h2]

theorem SegSLP.affineRepeatSLP_expand (G : SegSLP) (a b : Int) (reps : Nat) :
    (G.affineRepeatSLP a b reps).expand = expandAffineRepeatAux G.expand a b 0 reps := by
  let S := G.affineRepeatSLP a b reps
  have hget : S.rules[G.rules.length]? = some (.affineRepeat G.root a b reps) := by
    simp [S, SegSLP.affineRepeatSLP]
  change expandRule S.rules G.rules.length = expandAffineRepeatAux G.expand a b 0 reps
  rw [expandRule_eq_of_getElem? S.wf hget]; dsimp only
  exact congrArg (fun base => expandAffineRepeatAux base a b 0 reps)
    (expandRule_append_prefix G.wf _ G.root G.hroot)

inductive HierSegSLP where
  | atom (G : SegSLP)
  | shift (h : HierSegSLP) (da db : Int)
  | cat (h1 h2 : HierSegSLP)
  | affineRepeat (h : HierSegSLP) (a b : Int) (reps : Nat)
  | splicePeriodic (hR hB : HierSegSLP) (k i : Nat) (hi : i < k)
  | spliceAffine (hR hB : HierSegSLP) (a b : Int) (k i : Nat) (hi : i < k)

def HierSegSLP.expand : HierSegSLP → List Seg
  | .atom G => G.expand
  | .shift h da db => shiftSegs da db h.expand
  | .cat h1 h2 => h1.expand ++ h2.expand
  | .affineRepeat h a b reps => expandAffineRepeatAux h.expand a b 0 reps
  | .splicePeriodic hR hB k i _ =>
      (expandAffineRepeatAux hR.expand 0 0 0 i ++ hB.expand) ++
        expandAffineRepeatAux hR.expand 0 0 0 (k - i - 1)
  | .spliceAffine hR hB a b k i _ =>
      (expandAffineRepeatAux hR.expand a b 0 i ++ hB.expand) ++
        expandAffineRepeatAux hR.expand a b (i + 1) (k - i - 1)

def HierSegSLP.toPA (H : HierSegSLP) : PAHomeo :=
  ⟨simplifySegs H.expand, simplifySegs_canonical _⟩

def HierSegSLP.nodeBound : HierSegSLP → Nat
  | .atom G => G.size
  | .shift h _ _ => h.nodeBound + 1
  | .cat h1 h2 => h1.nodeBound + h2.nodeBound + 1
  | .affineRepeat h _ _ _ => h.nodeBound + 1
  | .splicePeriodic hR hB _ _ _ => hR.nodeBound + hB.nodeBound + 4
  | .spliceAffine hR hB _ _ _ _ _ => hR.nodeBound + hB.nodeBound + 5

def HierSegSLP.compile : HierSegSLP → SegSLP
  | .atom G => G
  | .shift h da db => h.compile.shiftSLP da db
  | .cat h1 h2 => h1.compile.catSLP h2.compile
  | .affineRepeat h a b reps => h.compile.affineRepeatSLP a b reps
  | .splicePeriodic hR hB k i hi => hR.compile.splicePeriodic hB.compile k i hi
  | .spliceAffine hR hB a b k i hi => hR.compile.spliceAffineRepeat hB.compile a b k i hi

theorem theorem_hierSegSLP_compile_sound (H : HierSegSLP) :
    H.compile.expand = H.expand ∧
    H.compile.toPA = H.toPA ∧
    H.compile.size ≤ H.nodeBound ∧
    (∀ x : DyadPos, evalSegSLP H.compile x = H.toPA.evalPt x) := by
  have hexp : H.compile.expand = H.expand := by
    induction H with
    | atom G => rfl
    | shift h da db ih => simp only [HierSegSLP.compile, HierSegSLP.expand, SegSLP.shiftSLP_expand, ih]
    | cat h1 h2 ih1 ih2 => simp only [HierSegSLP.compile, HierSegSLP.expand, SegSLP.catSLP_expand, ih1, ih2]
    | affineRepeat h a b reps ih => simp only [HierSegSLP.compile, HierSegSLP.expand, SegSLP.affineRepeatSLP_expand, ih]
    | splicePeriodic hR hB k i hi ihR ihB =>
      simp only [HierSegSLP.compile, HierSegSLP.expand, SegSLP.splicePeriodic_expand, ihR, ihB]
    | spliceAffine hR hB a b k i hi ihR ihB =>
      simp only [HierSegSLP.compile, HierSegSLP.expand, SegSLP.spliceAffineRepeat_expand, ihR, ihB]
  have hsz_all : ∀ H' : HierSegSLP, H'.compile.size ≤ H'.nodeBound := by
    intro H'
    induction H' with
    | atom G => exact Nat.le_refl _
    | shift h da db ih =>
      have h1 : (h.compile.shiftSLP da db).size = h.compile.size + 1 := by
        simp [SegSLP.shiftSLP, SegSLP.size]
      change (h.compile.shiftSLP da db).size ≤ h.nodeBound + 1; omega
    | cat h1 h2 ih1 ih2 =>
      have hc : (h1.compile.catSLP h2.compile).size = h1.compile.size + h2.compile.size + 1 := by
        simp [SegSLP.catSLP, SegSLP.size]; omega
      change (h1.compile.catSLP h2.compile).size ≤ h1.nodeBound + h2.nodeBound + 1; omega
    | affineRepeat h a b reps ih =>
      have hr : (h.compile.affineRepeatSLP a b reps).size = h.compile.size + 1 := by
        simp [SegSLP.affineRepeatSLP, SegSLP.size]
      change (h.compile.affineRepeatSLP a b reps).size ≤ h.nodeBound + 1; omega
    | splicePeriodic hR hB k i hi ihR ihB =>
      have hs := SegSLP.splicePeriodic_size hR.compile hB.compile k i hi
      change (hR.compile.splicePeriodic hB.compile k i hi).size ≤ hR.nodeBound + hB.nodeBound + 4; omega
    | spliceAffine hR hB a b k i hi ihR ihB =>
      have hs := SegSLP.spliceAffineRepeat_size hR.compile hB.compile a b k i hi
      change (hR.compile.spliceAffineRepeat hB.compile a b k i hi).size ≤ hR.nodeBound + hB.nodeBound + 5; omega
  have hsz : H.compile.size ≤ H.nodeBound := hsz_all H
  have hpa : H.compile.toPA = H.toPA := PAHomeo.ext (congrArg simplifySegs hexp)
  exact ⟨hexp, hpa, hsz, fun x => by rw [theorem_evalSegSLP_sound, hpa]⟩

theorem theorem_hierSegSLP_splice_O1_overhead
    (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (hi : i < k) :
    let Sp := G_R.splicePeriodic G_B k i hi
    let Sa := G_R.spliceAffineRepeat G_B a b k i hi
    (Sp.size = G_R.size + G_B.size + 4 ∧
     Sp.maxReps ≤ max (max G_R.maxReps G_B.maxReps) k ∧
     Sp.expand = (expandAffineRepeatAux G_R.expand 0 0 0 i ++ G_B.expand) ++
       expandAffineRepeatAux G_R.expand 0 0 0 (k - i - 1) ∧
     (∀ x : DyadPos, evalSegSLP Sp x = Sp.toPA.evalPt x) ∧
     (G_R.splicePeriodic G_R k i hi).toPA = (G_R.affineRepeatSLP 0 0 k).toPA) ∧
    (Sa.size = G_R.size + G_B.size + 5 ∧
     Sa.maxReps ≤ max (max G_R.maxReps G_B.maxReps) k ∧
     Sa.expand = (expandAffineRepeatAux G_R.expand a b 0 i ++ G_B.expand) ++
       expandAffineRepeatAux G_R.expand a b (i + 1) (k - i - 1) ∧
     (∀ x : DyadPos, evalSegSLP Sa x = Sa.toPA.evalPt x) ∧
     (G_B.expand = shiftSegs ((i : Int) * a) ((i : Int) * b) G_R.expand →
       Sa.toPA = (G_R.affineRepeatSLP a b k).toPA)) ∧
    (∀ r s k' : Nat, 6 ≤ r → 4 ≤ k' → r + s + 4 < (k' - 1) * r + s) := by
  refine ⟨⟨SegSLP.splicePeriodic_size G_R G_B k i hi,
           SegSLP.splicePeriodic_maxReps G_R G_B k i hi,
           SegSLP.splicePeriodic_expand G_R G_B k i hi,
           fun x => theorem_evalSegSLP_sound _ x,
           PAHomeo.ext (by
             simp only [SegSLP.toPA, SegSLP.splicePeriodic_noop_recovery, SegSLP.affineRepeatSLP_expand])⟩,
          ⟨SegSLP.spliceAffineRepeat_size G_R G_B a b k i hi,
           SegSLP.spliceAffineRepeat_maxReps G_R G_B a b k i hi,
           SegSLP.spliceAffineRepeat_expand G_R G_B a b k i hi,
           fun x => theorem_evalSegSLP_sound _ x,
           fun hB => PAHomeo.ext (by
             simp only [SegSLP.toPA, SegSLP.spliceAffineRepeat_noop_recovery G_R G_B a b k i hi hB,
                        SegSLP.affineRepeatSLP_expand])⟩,
          fun r s k' hr hk' => ?_⟩
  have h3 : 3 * r ≤ (k' - 1) * r := Nat.mul_le_mul_right r (by omega)
  omega

-- =============================================================================
-- 6B. Unconditional `P_raw` Subadditivity, `dd_raw_superadd = 0`, & Splice-Bounded iff
-- =============================================================================

theorem compAuxFuel_length_le (fuel : Nat) :
    ∀ hs gs : List Seg, (compAuxFuel fuel hs gs).length ≤ hs.length + gs.length := by
  induction fuel with
  | zero => intro hs gs; simp [compAuxFuel]
  | succ fuel ih =>
    intro hs gs
    cases hs with
    | nil => simp [compAuxFuel]
    | cons h hrest =>
      cases gs with
      | nil => simp [compAuxFuel]
      | cons g grest =>
        unfold compAuxFuel; dsimp only
        cases DyadPos.cmp (h.dx.scale h.logSlope) g.dx with
        | lt =>
          simp only [List.length_cons]
          have h1 := ih hrest (⟨g.dx.sub (h.dx.scale h.logSlope), g.logSlope⟩ :: grest)
          simp only [List.length_cons] at h1; omega
        | eq =>
          simp only [List.length_cons]
          have h1 := ih hrest grest; omega
        | gt =>
          simp only [List.length_cons]
          have h1 := ih (⟨h.dx.sub (g.dx.scale (-h.logSlope)), h.logSlope⟩ :: hrest) grest
          simp only [List.length_cons] at h1; omega

theorem mergeAdjAux_length_le (cur : Seg) (rest : List Seg) :
    (mergeAdjAux cur rest).length ≤ rest.length + 1 := by
  induction rest generalizing cur with
  | nil => simp [mergeAdjAux]
  | cons y ys ih =>
    unfold mergeAdjAux
    by_cases h : cur.logSlope = y.logSlope
    · rw [if_pos h]; have := ih ⟨cur.dx.add y.dx, cur.logSlope⟩; simp only [List.length_cons]; omega
    · rw [if_neg h]; have := ih y; simp only [List.length_cons]; omega

theorem mergeAdj_length_le (l : List Seg) : (mergeAdj l).length ≤ l.length := by
  cases l with
  | nil => simp [mergeAdj]
  | cons x xs =>
    simp only [mergeAdj, List.length_cons]
    exact mergeAdjAux_length_le x xs

theorem dropTrailZero_length_le (l : List Seg) : (dropTrailZero l).length ≤ l.length := by
  induction l with
  | nil => simp [dropTrailZero]
  | cons x xs ih =>
    unfold dropTrailZero
    cases hd : dropTrailZero xs with
    | nil => by_cases h0 : x.logSlope = 0 <;> simp [h0]
    | cons y ys => rw [hd] at ih; simp only [List.length_cons] at ih ⊢; omega

theorem simplifySegs_length_le (l : List Seg) : (simplifySegs l).length ≤ l.length :=
  Nat.le_trans (dropTrailZero_length_le _) (mergeAdj_length_le _)

theorem theorem_pa_comp_segs_length_le (h g : PAHomeo) :
    (h.comp g).segs.length ≤ h.segs.length + g.segs.length :=
  Nat.le_trans (simplifySegs_length_le _) (compAuxFuel_length_le _ h.segs g.segs)

theorem theorem_pa_pieces_subadditive (h g : PAHomeo) :
    (h.comp g).pieces ≤ h.pieces + g.pieces - 1 ∧
    (h.comp g).pieces ≤ h.pieces + g.pieces := by
  have hlen := theorem_pa_comp_segs_length_le h g
  unfold PAHomeo.pieces
  exact ⟨by omega, by omega⟩

theorem theorem_pa_pieces_inv_le (g : PAHomeo) : g.inv.pieces ≤ g.pieces := by
  unfold PAHomeo.inv PAHomeo.pieces invSegs; dsimp only
  have h1 := simplifySegs_length_le (g.segs.map (fun s => ⟨s.dx.scale s.logSlope, -s.logSlope⟩))
  rw [List.length_map] at h1; omega

theorem theorem_pa_pieces_lift_le (g : PAHomeo) : g.lift.pieces ≤ g.pieces + 1 := by
  unfold PAHomeo.lift PAHomeo.pieces; dsimp only
  have h1 := simplifySegs_length_le (⟨DyadPos.one, 0⟩ :: g.segs)
  simp only [List.length_cons] at h1; omega

def rawPieceMeasure : GlobalCompMeasure where
  mu      := PAHomeo.pieces
  c_comp  := 1
  hc_pos  := Nat.le_refl 1
  hmu_pos := fun f => by unfold PAHomeo.pieces; omega
  hinv    := fun f => by have := theorem_pa_pieces_inv_le f; omega
  hlift   := fun f => by have := theorem_pa_pieces_lift_le f; omega
  hcomp   := fun h g => by have := (theorem_pa_pieces_subadditive h g).2; omega

def SegSLP.emptySLP : SegSLP where
  rules := [.empty]
  wf := fun i hi => by
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this; trivial
  root := 0
  hroot := Nat.zero_lt_succ 0

def SegSLP.ofSegs : List Seg → SegSLP
  | [] => SegSLP.emptySLP
  | [s] => SegSLP.singleSLP s
  | s :: t :: rest => (SegSLP.singleSLP s).catSLP (SegSLP.ofSegs (t :: rest))

theorem SegSLP.ofSegs_expand (l : List Seg) : (SegSLP.ofSegs l).expand = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => rfl
    | cons t ts =>
      unfold SegSLP.ofSegs
      rw [SegSLP.catSLP_expand, ih]
      rfl

def SegSLP.ofPA (f : PAHomeo) : SegSLP := SegSLP.ofSegs f.segs

theorem SegSLP.ofPA_toPA (f : PAHomeo) : (SegSLP.ofPA f).toPA = f := by
  apply PAHomeo.ext
  change simplifySegs (SegSLP.ofSegs f.segs).expand = f.segs
  rw [SegSLP.ofSegs_expand, simplifySegs_of_canonical f.segs f.canonical]

def QuotDeriv.ddSuperAdd (M : GlobalCompMeasure) (C : Nat) : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.ddSuperAdd M C
  | .lift t => t.ddSuperAdd M C
  | .comp t1 t2 =>
    let d := max (t1.ddSuperAdd M C) (t2.ddSuperAdd M C)
    if M.mu (t1.eval.comp t2.eval) > M.mu t1.eval + M.mu t2.eval + C then d + 1 else d

def SymDag.ddSuperAdd (M : GlobalCompMeasure) (C : Nat) (d : SymDag) : Nat :=
  d.toQuotDeriv.ddSuperAdd M C

def netMaxDDSuperAdd (M : GlobalCompMeasure) (C : Nat) (net : LS10Net SymDag) : Nat :=
  max (net.nodes.foldl (fun acc nd => max acc (nd.wire.ddSuperAdd M C)) 0)
      (net.mates.foldl (fun acc e => max acc (e.2.2.ddSuperAdd M C)) 0)

theorem foldl_max_zero_of_all_zero {α : Type} (l : List α) (f : α → Nat) (hz : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => max acc (f x)) 0 = 0 := by
  have hgen : ∀ (xs : List α) (init : Nat), (∀ x ∈ xs, f x = 0) →
      xs.foldl (fun acc x => max acc (f x)) init = init := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro init hy
      simp only [List.foldl_cons, hy y (List.Mem.head _), Nat.max_zero]
      exact ih init (fun x hx => hy x (List.Mem.tail _ hx))
  exact hgen l 0 hz

theorem theorem_splice_bounded_iff_ddSuperAdd_zero (M : GlobalCompMeasure) (C : Nat) :
    (∀ f g : PAHomeo, M.mu (f.comp g) ≤ M.mu f + M.mu g + C) ↔
    (∀ d : SymDag, d.ddSuperAdd M C = 0) := by
  constructor
  · intro hsub d
    have hq : ∀ t : QuotDeriv, t.ddSuperAdd M C = 0 := by
      intro t; induction t with
      | atom _ => rfl
      | inv _ ih => exact ih
      | lift _ ih => exact ih
      | comp t1 t2 ih1 ih2 =>
        unfold QuotDeriv.ddSuperAdd
        have hle := hsub t1.eval t2.eval
        have hnot : ¬ (M.mu (t1.eval.comp t2.eval) > M.mu t1.eval + M.mu t2.eval + C) := by omega
        rw [if_neg hnot, ih1, ih2]; rfl
    exact hq d.toQuotDeriv
  · intro hzero f g
    have h := hzero (.compSym (.atom (SegSLP.ofPA f)) (.atom (SegSLP.ofPA g)))
    simp only [SymDag.ddSuperAdd, SymDag.toQuotDeriv, QuotDeriv.ddSuperAdd, QuotDeriv.eval,
               SegSLP.ofPA_toPA, Nat.max_self] at h
    by_cases hgt : M.mu (f.comp g) > M.mu f + M.mu g + C
    · rw [if_pos hgt] at h; cases h
    · omega

theorem theorem_raw_mul_delta_requires_two_large (h g : PAHomeo) (delta : Nat)
    (hgt : (h.comp g).pieces > max h.pieces g.pieces + delta) :
    delta + 2 ≤ min h.pieces g.pieces := by
  have hsub := (theorem_pa_pieces_subadditive h g).1
  have hpos_h : 1 ≤ h.pieces := by unfold PAHomeo.pieces; omega
  have hpos_g : 1 ≤ g.pieces := by unfold PAHomeo.pieces; omega
  omega

theorem theorem_ls10_raw_piece_subadditive_and_dd_raw_superadd_zero :
    (∀ h g : PAHomeo, (h.comp g).pieces ≤ h.pieces + g.pieces - 1) ∧
    (∀ d : SymDag, d.ddSuperAdd rawPieceMeasure 0 = 0) ∧
    (∀ (ops : WireOps SymDag) (u : Nat) (t : UTTerm) (withNfrc : Bool) (netU : LS10Net SymDag) (decs : List LS10Decision),
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs) →
      netMaxDDSuperAdd rawPieceMeasure 0 netU = 0) ∧
    (∀ (M : GlobalCompMeasure) (C : Nat),
      (∀ f g : PAHomeo, M.mu (f.comp g) ≤ M.mu f + M.mu g + C) ↔ (∀ d : SymDag, d.ddSuperAdd M C = 0)) ∧
    (∀ (h g : PAHomeo) (delta : Nat),
      (h.comp g).pieces > max h.pieces g.pieces + delta → delta + 2 ≤ min h.pieces g.pieces) := by
  have hraw0 : ∀ d : SymDag, d.ddSuperAdd rawPieceMeasure 0 = 0 :=
    (theorem_splice_bounded_iff_ddSuperAdd_zero rawPieceMeasure 0).mp
      (fun f g => (theorem_pa_pieces_subadditive f g).2)
  refine ⟨fun h g => (theorem_pa_pieces_subadditive h g).1,
          hraw0,
          fun _ _ _ _ netU _ _ => ?_,
          theorem_splice_bounded_iff_ddSuperAdd_zero,
          theorem_raw_mul_delta_requires_two_large⟩
  unfold netMaxDDSuperAdd
  rw [foldl_max_zero_of_all_zero netU.nodes (fun nd => nd.wire.ddSuperAdd rawPieceMeasure 0) (fun nd _ => hraw0 nd.wire),
      foldl_max_zero_of_all_zero netU.mates (fun e => e.2.2.ddSuperAdd rawPieceMeasure 0) (fun e _ => hraw0 e.2.2)]
  rfl

-- =============================================================================
-- 6C. Strahler Subadditive Depth `ddStrahler`, Infinite-Family Separation, & Capstone
-- =============================================================================

def QuotDeriv.ddStrahler (M : GlobalCompMeasure) (delta C : Nat) : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.ddStrahler M delta C
  | .lift t => t.ddStrahler M delta C
  | .comp t1 t2 =>
    let s1 := t1.ddStrahler M delta C
    let s2 := t2.ddStrahler M delta C
    if M.mu (t1.eval.comp t2.eval) ≤ max (M.mu t1.eval) (M.mu t2.eval) + delta then
      max s1 s2
    else if M.mu (t1.eval.comp t2.eval) ≤ M.mu t1.eval + M.mu t2.eval + C then
      if s1 = s2 then s1 + 1 else max s1 s2
    else
      max s1 s2 + 1

def SymDag.ddStrahler (M : GlobalCompMeasure) (delta C : Nat) (d : SymDag) : Nat :=
  d.toQuotDeriv.ddStrahler M delta C

def netMaxDDStrahler (M : GlobalCompMeasure) (delta C : Nat) (net : LS10Net SymDag) : Nat :=
  max (net.nodes.foldl (fun acc nd => max acc (nd.wire.ddStrahler M delta C)) 0)
      (net.mates.foldl (fun acc e => max acc (e.2.2.ddStrahler M delta C)) 0)

theorem netMaxDDStrahler_le_iff (M : GlobalCompMeasure) (delta C : Nat) (net : LS10Net SymDag) (K : Nat) :
    netMaxDDStrahler M delta C net ≤ K ↔
    (∀ nd ∈ net.nodes, nd.wire.ddStrahler M delta C ≤ K) ∧
    (∀ e ∈ net.mates, e.2.2.ddStrahler M delta C ≤ K) := by
  unfold netMaxDDStrahler
  have hfold : ∀ {α : Type} (l : List α) (f : α → Nat) (init : Nat),
      l.foldl (fun acc x => max acc (f x)) init ≤ K ↔ init ≤ K ∧ ∀ x ∈ l, f x ≤ K := by
    intro α l f; induction l with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init; simp only [List.foldl_cons, ih, Nat.max_le]
      constructor
      · rintro ⟨⟨hi, hy⟩, hys⟩
        exact ⟨hi, fun x hx => by cases hx with | head => exact hy | tail _ ht => exact hys x ht⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall y (List.Mem.head _)⟩, fun x hx => hall x (List.Mem.tail _ hx)⟩
  rw [Nat.max_le, hfold, hfold]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨Nat.zero_le K, h1⟩, ⟨Nat.zero_le K, h2⟩⟩

theorem theorem_ddStrahler_le_ddMul (M : GlobalCompMeasure) (delta C : Nat) (t : QuotDeriv) :
    t.ddStrahler M delta C ≤ t.ddMulG M delta := by
  induction t with
  | atom _ => exact Nat.le_refl 0
  | inv _ ih => exact ih
  | lift _ ih => exact ih
  | comp t1 t2 ih1 ih2 =>
    unfold QuotDeriv.ddStrahler QuotDeriv.ddMulG
    dsimp only
    by_cases hle : M.mu (t1.eval.comp t2.eval) ≤ max (M.mu t1.eval) (M.mu t2.eval) + delta
    · have hnot : ¬ (M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) + delta) := by omega
      rw [if_pos hle, if_neg hnot]; omega
    · have hgt : M.mu (t1.eval.comp t2.eval) > max (M.mu t1.eval) (M.mu t2.eval) + delta := by omega
      rw [if_neg hle, if_pos hgt]
      by_cases hsub : M.mu (t1.eval.comp t2.eval) ≤ M.mu t1.eval + M.mu t2.eval + C
      · rw [if_pos hsub]
        by_cases heq : t1.ddStrahler M delta C = t2.ddStrahler M delta C
        · rw [if_pos heq]; omega
        · rw [if_neg heq]; omega
      · rw [if_neg hsub]; omega

private theorem pow_succ_add_ge (m s : Nat) (hs : 1 ≤ s) :
    (m + 1) ^ (s + 1) + (m + 1) ^ s + 1 ≤ (m + 2) ^ (s + 1) := by
  induction s with
  | zero => omega
  | succ s' ih =>
    cases s' with
    | zero =>
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have h2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    | succ k =>
      have hrec := ih (by omega)
      have hstep : ((m + 1) ^ (k + 2) + (m + 1) ^ (k + 1) + 1) * (m + 2) ≤ (m + 2) ^ (k + 3) := by
        rw [Nat.pow_succ (m + 2) (k + 2)]
        exact Nat.mul_le_mul_right (m + 2) hrec
      have hexp : ((m + 1) ^ (k + 2) + (m + 1) ^ (k + 1) + 1) * (m + 2) =
          (m + 1) ^ (k + 3) + (m + 1) ^ (k + 2) + (m + 1) ^ (k + 1) * (m + 2) + (m + 2) := by
        rw [Nat.pow_succ (m + 1) (k + 2), Nat.add_mul, Nat.add_mul,
            Nat.mul_add ((m + 1) ^ (k + 2)) (m + 1) 1, Nat.mul_one, Nat.one_mul]
      rw [hexp] at hstep
      have hgoal : (m + 1) ^ (k + 3) + (m + 1) ^ (k + 2) + 1 ≤ (m + 2) ^ (k + 3) := by omega
      exact hgoal

private theorem pow_succ_ge_add_one (m s : Nat) :
    (m + 1) ^ (s + 1) + 1 ≤ (m + 2) ^ (s + 1) := by
  induction s with
  | zero => simp [Nat.pow_succ]
  | succ k ih =>
    have hstep : ((m + 1) ^ (k + 1) + 1) * (m + 2) ≤ (m + 2) ^ (k + 2) := by
      rw [Nat.pow_succ (m + 2) (k + 1)]
      exact Nat.mul_le_mul_right (m + 2) ih
    have hexp : ((m + 1) ^ (k + 1) + 1) * (m + 2) =
        (m + 1) ^ (k + 2) + (m + 1) ^ (k + 1) + (m + 2) := by
      rw [Nat.pow_succ (m + 1) (k + 1), Nat.add_mul,
          Nat.mul_add ((m + 1) ^ (k + 1)) (m + 1) 1, Nat.mul_one, Nat.one_mul]
    rw [hexp] at hstep
    have hgoal : (m + 1) ^ (k + 2) + 1 ≤ (m + 2) ^ (k + 2) := by omega
    exact hgoal

theorem theorem_strahler_subadditive_poly_bound
    (M : GlobalCompMeasure) (delta C B : Nat) (t : QuotDeriv)
    (hat : t.allAtomsBoundedG M B) :
    let A := max (max B delta) (max C 2)
    let R := 2 * M.c_comp
    M.mu t.eval ≤ A * (t.height + 1) ^ (t.ddStrahler M delta C + 1) * R ^ (t.ddStrahler M delta C) := by
  dsimp only
  let A := max (max B delta) (max C 2)
  let R := 2 * M.c_comp
  have hBA : B ≤ A := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hdA : delta ≤ A := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hCA : C ≤ A := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h2A : 2 ≤ A := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hR_pos : 1 ≤ R := by have := M.hc_pos; omega
  have hpowR_pos : ∀ k : Nat, 1 ≤ R ^ k := fun k => Nat.one_le_pow k R hR_pos
  have hpowR_mono : ∀ {x y : Nat}, x ≤ y → R ^ x ≤ R ^ y := fun h => Nat.pow_le_pow_right hR_pos h
  have hpow_mono_both : ∀ {h1 h2 s1 s2 : Nat}, h1 ≤ h2 → s1 ≤ s2 →
      A * (h1 + 1) ^ (s1 + 1) * R ^ s1 ≤ A * (h2 + 1) ^ (s2 + 1) * R ^ s2 := by
    intro h1 h2 s1 s2 hh hs
    have hp1 : (h1 + 1) ^ (s1 + 1) ≤ (h2 + 1) ^ (s1 + 1) := Nat.pow_le_pow_left (by omega) _
    have hp2 : (h2 + 1) ^ (s1 + 1) ≤ (h2 + 1) ^ (s2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.le_trans hp1 hp2)) (hpowR_mono hs)
  induction t with
  | atom f =>
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddStrahler, Nat.zero_add,
               Nat.pow_one, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans hat hBA
  | inv t1 ih =>
    have hrec := ih hat
    have hi := M.hinv t1.eval
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddStrahler]
    have hstep := pow_succ_ge_add_one t1.height (t1.ddStrahler M delta C)
    have h1le : 1 ≤ A * R ^ (t1.ddStrahler M delta C) := by
      have hp := hpowR_pos (t1.ddStrahler M delta C)
      calc 1 = 1 * 1 := rfl
        _ ≤ A * R ^ (t1.ddStrahler M delta C) := Nat.mul_le_mul (by omega) hp
    have hmul : A * ((t1.height + 1) ^ (t1.ddStrahler M delta C + 1) + 1) * R ^ (t1.ddStrahler M delta C) ≤
        A * (t1.height + 2) ^ (t1.ddStrahler M delta C + 1) * R ^ (t1.ddStrahler M delta C) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hstep)
    have heq : A * ((t1.height + 1) ^ (t1.ddStrahler M delta C + 1) + 1) * R ^ (t1.ddStrahler M delta C) =
        A * (t1.height + 1) ^ (t1.ddStrahler M delta C + 1) * R ^ (t1.ddStrahler M delta C) +
        A * R ^ (t1.ddStrahler M delta C) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [heq] at hmul
    exact Nat.le_trans hi (Nat.le_trans (Nat.add_le_add hrec h1le) hmul)
  | lift t1 ih =>
    have hrec := ih hat
    have hl := M.hlift t1.eval
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddStrahler]
    have hstep := pow_succ_ge_add_one t1.height (t1.ddStrahler M delta C)
    have h2le : 2 ≤ A * R ^ (t1.ddStrahler M delta C) := by
      have hp := hpowR_pos (t1.ddStrahler M delta C)
      calc 2 = 2 * 1 := rfl
        _ ≤ A * R ^ (t1.ddStrahler M delta C) := Nat.mul_le_mul h2A hp
    have hmul : A * ((t1.height + 1) ^ (t1.ddStrahler M delta C + 1) + 1) * R ^ (t1.ddStrahler M delta C) ≤
        A * (t1.height + 2) ^ (t1.ddStrahler M delta C + 1) * R ^ (t1.ddStrahler M delta C) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hstep)
    have heq : A * ((t1.height + 1) ^ (t1.ddStrahler M delta C + 1) + 1) * R ^ (t1.ddStrahler M delta C) =
        A * (t1.height + 1) ^ (t1.ddStrahler M delta C + 1) * R ^ (t1.ddStrahler M delta C) +
        A * R ^ (t1.ddStrahler M delta C) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [heq] at hmul
    exact Nat.le_trans hl (Nat.le_trans (Nat.add_le_add hrec h2le) hmul)
  | comp t1 t2 ih1 ih2 =>
    rcases hat with ⟨hat1, hat2⟩
    have hrec1 := ih1 hat1
    have hrec2 := ih2 hat2
    let m := max t1.height t2.height
    let s1 := t1.ddStrahler M delta C
    let s2 := t2.ddStrahler M delta C
    let sm := max s1 s2
    have hle1 : M.mu t1.eval ≤ A * (m + 1) ^ (s1 + 1) * R ^ s1 :=
      Nat.le_trans hrec1 (hpow_mono_both (Nat.le_max_left _ _) (Nat.le_refl _))
    have hle2 : M.mu t2.eval ≤ A * (m + 1) ^ (s2 + 1) * R ^ s2 :=
      Nat.le_trans hrec2 (hpow_mono_both (Nat.le_max_right _ _) (Nat.le_refl _))
    have hle1m : M.mu t1.eval ≤ A * (m + 1) ^ (sm + 1) * R ^ sm :=
      Nat.le_trans hle1 (hpow_mono_both (Nat.le_refl _) (Nat.le_max_left _ _))
    have hle2m : M.mu t2.eval ≤ A * (m + 1) ^ (sm + 1) * R ^ sm :=
      Nat.le_trans hle2 (hpow_mono_both (Nat.le_refl _) (Nat.le_max_right _ _))
    simp only [QuotDeriv.eval, QuotDeriv.height, QuotDeriv.ddStrahler]
    by_cases hdle : M.mu (t1.eval.comp t2.eval) ≤ max (M.mu t1.eval) (M.mu t2.eval) + delta
    · rw [if_pos hdle]
      have hmax : max (M.mu t1.eval) (M.mu t2.eval) ≤ A * (m + 1) ^ (sm + 1) * R ^ sm :=
        Nat.max_le.mpr ⟨hle1m, hle2m⟩
      have hd_le : delta ≤ A * R ^ sm := by
        calc delta = delta * 1 := (Nat.mul_one delta).symm
          _ ≤ A * R ^ sm := Nat.mul_le_mul hdA (hpowR_pos sm)
      have hstep := pow_succ_ge_add_one m sm
      have hmul : A * ((m + 1) ^ (sm + 1) + 1) * R ^ sm ≤ A * (m + 2) ^ (sm + 1) * R ^ sm :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hstep)
      have heq : A * ((m + 1) ^ (sm + 1) + 1) * R ^ sm = A * (m + 1) ^ (sm + 1) * R ^ sm + A * R ^ sm := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      rw [heq] at hmul
      exact Nat.le_trans hdle (Nat.le_trans (Nat.add_le_add hmax hd_le) hmul)
    · rw [if_neg hdle]
      have hinc_branch : M.mu (t1.eval.comp t2.eval) ≤ A * (m + 2) ^ (sm + 2) * R ^ (sm + 1) := by
        have hcmp := M.hcomp t1.eval t2.eval
        have hsum : M.mu t1.eval + M.mu t2.eval ≤ 2 * (A * (m + 1) ^ (sm + 1) * R ^ sm) := by omega
        have hmul1 := Nat.mul_le_mul_left M.c_comp hsum
        have heq1 : M.c_comp * (2 * (A * (m + 1) ^ (sm + 1) * R ^ sm)) =
            A * (m + 1) ^ (sm + 1) * R ^ (sm + 1) := by
          rw [Nat.pow_succ R sm]
          dsimp only [R]
          rw [← Nat.mul_assoc M.c_comp 2, Nat.mul_comm M.c_comp 2,
              Nat.mul_comm (2 * M.c_comp), Nat.mul_assoc (A * (m + 1) ^ (sm + 1))]
        rw [heq1] at hmul1
        have hgrow : (m + 1) ^ (sm + 1) ≤ (m + 2) ^ (sm + 2) :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
        exact Nat.le_trans hcmp (Nat.le_trans hmul1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hgrow)))
      by_cases hsub : M.mu (t1.eval.comp t2.eval) ≤ M.mu t1.eval + M.mu t2.eval + C
      · rw [if_pos hsub]
        by_cases heq : s1 = s2
        · rw [if_pos heq]
          have hsm : t1.ddStrahler M delta C = sm := by simp [sm, s1, heq]
          change M.mu (t1.eval.comp t2.eval) ≤
            A * (m + 2) ^ (t1.ddStrahler M delta C + 2) * R ^ (t1.ddStrahler M delta C + 1)
          rw [hsm]; exact hinc_branch
        · rw [if_neg heq]
          have hsm_pos : 1 ≤ sm := by omega
          have hsmall_plus_large : M.mu t1.eval + M.mu t2.eval ≤
              A * (m + 1) ^ (sm + 1) * R ^ sm + A * (m + 1) ^ sm * R ^ sm := by
            have hle_sm_minus : ∀ x : Nat, x < sm →
                A * (m + 1) ^ (x + 1) * R ^ x ≤ A * (m + 1) ^ sm * R ^ sm := by
              intro x hx
              have hp1 : (m + 1) ^ (x + 1) ≤ (m + 1) ^ sm := Nat.pow_le_pow_right (by omega) (by omega)
              exact Nat.mul_le_mul (Nat.mul_le_mul_left A hp1) (hpowR_mono (by omega))
            by_cases hlt1 : s1 < s2
            · have h1s := Nat.le_trans hle1 (hle_sm_minus s1 (by omega)); omega
            · have h2s := Nat.le_trans hle2 (hle_sm_minus s2 (by omega)); omega
          have hC_le : C ≤ A * R ^ sm := by
            calc C = C * 1 := (Nat.mul_one C).symm
              _ ≤ A * R ^ sm := Nat.mul_le_mul hCA (hpowR_pos sm)
          have hstep := pow_succ_add_ge m sm hsm_pos
          have hmul : A * ((m + 1) ^ (sm + 1) + (m + 1) ^ sm + 1) * R ^ sm ≤
              A * (m + 2) ^ (sm + 1) * R ^ sm :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hstep)
          have heq2 : A * ((m + 1) ^ (sm + 1) + (m + 1) ^ sm + 1) * R ^ sm =
              A * (m + 1) ^ (sm + 1) * R ^ sm + A * (m + 1) ^ sm * R ^ sm + A * R ^ sm := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
          rw [heq2] at hmul
          exact Nat.le_trans hsub (Nat.le_trans (Nat.add_le_add hsmall_plus_large hC_le) hmul)
      · rw [if_neg hsub]; exact hinc_branch

private theorem compAuxFuel_consume_flat (fuel : Nat) :
    ∀ (hs tail : List Seg) (W : DyadPos),
      hs.length + tail.length + 1 ≤ fuel →
      segsOptHeight hs = some W →
      compAuxFuel fuel hs (⟨W, 0⟩ :: tail) = hs ++ tail := by
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro hs tail W hfl hH
    cases hs with
    | nil => unfold segsOptHeight at hH; cases hH
    | cons h hrest =>
      unfold compAuxFuel; dsimp only
      cases hrest with
      | nil =>
        simp only [segsOptHeight, optAddPos] at hH
        injection hH with heq
        rw [heq, (DyadPos.cmp_eq_iff W W).mpr rfl]
        cases fuel <;> simp [compAuxFuel, Int.add_zero]
      | cons h2 hrest2 =>
        have hne : h2 :: hrest2 ≠ [] := List.cons_ne_nil _ _
        rcases segsOptHeight_some_of_ne_nil hne with ⟨hTail, hhTail⟩
        change optAddPos (some (h.dx.scale h.logSlope)) (segsOptHeight (h2 :: hrest2)) = some W at hH
        rw [hhTail] at hH
        simp only [optAddPos] at hH
        injection hH with hW
        have hlt : (h.dx.scale h.logSlope).cmp W = .lt := by
          rw [← hW]; exact DyadPos.cmp_lt_add_right _ _
        rw [hlt]
        have hsub : W.sub (h.dx.scale h.logSlope) = hTail := by
          rw [← hW]; exact DyadPos.add_sub_left _ _
        rw [hsub, Int.add_zero]
        have hrec := ih (h2 :: hrest2) tail hTail (by simp only [List.length_cons] at hfl ⊢; omega) hhTail
        rw [hrec]; rfl

def dyadInv16 : DyadPos := ⟨0, -4⟩
def dyadInv8  : DyadPos := ⟨0, -3⟩

def bumpBlock3 : List Seg := [⟨dyadInv16, 1⟩, ⟨dyadInv16, 0⟩, ⟨dyadInv8, -1⟩]
def unitBump12 : List Seg := bumpBlock3 ++ bumpBlock3 ++ bumpBlock3 ++ bumpBlock3

private theorem unitBump12_len : unitBump12.length = 12 := rfl
private theorem unitBump12_canonical : CanonicalSegs unitBump12 := by
  simp [unitBump12, bumpBlock3, CanonicalSegs, slopesOf, AdjacentDistinct]
private theorem unitBump12_height : segsOptHeight unitBump12 = some DyadPos.one := by decide

def repeatUnitBump12 : Nat → List Seg
  | 0 => []
  | m + 1 => repeatUnitBump12 m ++ unitBump12

private theorem repeatUnitBump12_len (m : Nat) : (repeatUnitBump12 m).length = 12 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [repeatUnitBump12, ih, unitBump12_len]; omega

private def dyadPos_natAdd : Nat → DyadPos
  | 0 => DyadPos.one
  | k + 1 => (dyadPos_natAdd k).add DyadPos.one

private theorem repeatUnitBump12_height (k : Nat) :
    segsOptHeight (repeatUnitBump12 (k + 1)) = some (dyadPos_natAdd k) := by
  induction k with
  | zero => exact unitBump12_height
  | succ k ih =>
    change segsOptHeight (repeatUnitBump12 (k + 1) ++ unitBump12) = some ((dyadPos_natAdd k).add DyadPos.one)
    rw [segsOptHeight_append, ih, unitBump12_height]; rfl

private theorem adjacentDistinct_append_bump (l : List Seg)
    (h1 : AdjacentDistinct (l.map (·.logSlope)))
    (hlast : ∀ s, l.getLast? = some s → s.logSlope ≠ 1) :
    AdjacentDistinct ((l ++ unitBump12).map (·.logSlope)) := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    simp [unitBump12, bumpBlock3, AdjacentDistinct]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      have hx : x.logSlope ≠ 1 := hlast x rfl
      simp [unitBump12, bumpBlock3, AdjacentDistinct, hx]
    | cons y ys =>
      simp only [List.cons_append, List.map_cons]
      have htail := ih h1.2 (fun s hs => hlast s (by simpa [List.getLast?_cons_cons] using hs))
      exact ⟨h1.1, htail⟩

private theorem getLast?_append_of_ne_nil_local {α : Type} (l1 l2 : List α) (h : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => exact False.elim (h rfl)
      | cons y ys => simp [List.getLast?_cons_cons]
    | cons z zs =>
      simp only [List.cons_append, List.getLast?_cons_cons]
      exact ih

private theorem repeatUnitBump12_getLast (k : Nat) :
    (repeatUnitBump12 (k + 1)).getLast? = some ⟨dyadInv8, -1⟩ := by
  change (repeatUnitBump12 k ++ unitBump12).getLast? = some ⟨dyadInv8, -1⟩
  rw [getLast?_append_of_ne_nil_local _ _ (by decide)]
  rfl

private theorem repeatUnitBump12_canonical (m : Nat) : CanonicalSegs (repeatUnitBump12 m) := by
  induction m with
  | zero => simp [repeatUnitBump12, CanonicalSegs, slopesOf, AdjacentDistinct]
  | succ m ih =>
    cases m with
    | zero => exact unitBump12_canonical
    | succ k =>
      have hstrip : ∀ xs : List Int, AdjacentDistinct (xs ++ [0]) → AdjacentDistinct xs := by
        intro xs; induction xs with
        | nil => intro _; trivial
        | cons u us ihu => cases us with | nil => intro _; trivial | cons _ _ => intro h; exact ⟨h.1, ihu h.2⟩
      have hadj_prev := hstrip _ ih
      have hadj := adjacentDistinct_append_bump (repeatUnitBump12 (k + 1)) hadj_prev (fun s hs => by
        rw [repeatUnitBump12_getLast] at hs; injection hs with h; rw [← h]; decide)
      have hadd0 : ∀ (l : List Seg), AdjacentDistinct (l.map (·.logSlope)) →
          (∀ s, l.getLast? = some s → s.logSlope ≠ 0) → CanonicalSegs l := by
        intro l; induction l with
        | nil => intro _ _; simp [CanonicalSegs, slopesOf, AdjacentDistinct]
        | cons a tl ihl =>
          intro ha hl
          cases tl with
          | nil =>
            have ha0 : a.logSlope ≠ 0 := hl a rfl
            simp [CanonicalSegs, slopesOf, AdjacentDistinct, ha0]
          | cons b bs =>
            have hrec := ihl ha.2 (fun s hs => hl s (by simpa [List.getLast?_cons_cons] using hs))
            unfold CanonicalSegs slopesOf at hrec ⊢
            simp only [List.map_cons, List.cons_append] at hrec ⊢
            exact ⟨ha.1, hrec⟩
      exact hadd0 (repeatUnitBump12 (k + 2)) hadj (fun s hs => by
        rw [repeatUnitBump12_getLast] at hs; injection hs with h; rw [← h]; decide)

def disjointBumpAt : Nat → PAHomeo
  | 0 => ⟨unitBump12, unitBump12_canonical⟩
  | k + 1 =>
    ⟨⟨dyadPos_natAdd k, 0⟩ :: unitBump12, by
      simp [unitBump12, bumpBlock3, CanonicalSegs, slopesOf, AdjacentDistinct]⟩

def disjointBumpChain : Nat → QuotDeriv
  | 0 => .atom (disjointBumpAt 0)
  | m + 1 => .comp (disjointBumpChain m) (.atom (disjointBumpAt (m + 1)))

private theorem disjointBumpChain_eval (m : Nat) :
    (disjointBumpChain m).eval = ⟨repeatUnitBump12 (m + 1), repeatUnitBump12_canonical (m + 1)⟩ := by
  induction m with
  | zero => apply PAHomeo.ext; rfl
  | succ m ih =>
    apply PAHomeo.ext
    simp only [disjointBumpChain, QuotDeriv.eval, ih, disjointBumpAt, PAHomeo.comp, compAux]
    have hcons := compAuxFuel_consume_flat
      ((repeatUnitBump12 (m + 1)).length + (⟨dyadPos_natAdd m, 0⟩ :: unitBump12).length)
      (repeatUnitBump12 (m + 1)) unitBump12 (dyadPos_natAdd m) (by simp; omega) (repeatUnitBump12_height m)
    rw [hcons]
    exact simplifySegs_of_canonical (repeatUnitBump12 (m + 2)) (repeatUnitBump12_canonical (m + 2))

theorem theorem_ddStrahler_linear_chain_separation (m : Nat) (hm : 1 ≤ m) :
    (disjointBumpChain m).ddMulG rawPieceMeasure 8 = m ∧
    (disjointBumpChain m).ddStrahler rawPieceMeasure 8 0 = 1 := by
  have hmul : ∀ k : Nat, (disjointBumpChain k).ddMulG rawPieceMeasure 8 = k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      unfold disjointBumpChain QuotDeriv.ddMulG
      rw [ih]
      have h1 : (disjointBumpChain k).eval.pieces = 12 * (k + 1) + 1 := by
        rw [disjointBumpChain_eval]; simp [PAHomeo.pieces, repeatUnitBump12_len]
      have h2 : (disjointBumpAt (k + 1)).pieces = 14 := rfl
      have h3 : ((disjointBumpChain k).eval.comp (disjointBumpAt (k + 1))).pieces = 12 * (k + 2) + 1 := by
        change (disjointBumpChain (k + 1)).eval.pieces = 12 * (k + 2) + 1
        rw [disjointBumpChain_eval]; simp [PAHomeo.pieces, repeatUnitBump12_len]
      change (if ((disjointBumpChain k).eval.comp (disjointBumpAt (k + 1))).pieces >
          max (disjointBumpChain k).eval.pieces (disjointBumpAt (k + 1)).pieces + 8
        then max k 0 + 1 else max k 0) = k + 1
      rw [h1, h2, h3, if_pos (by omega)]; omega
  have hst : ∀ k : Nat, 1 ≤ k → (disjointBumpChain k).ddStrahler rawPieceMeasure 8 0 = 1 := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        unfold disjointBumpChain QuotDeriv.ddStrahler
        have h1 : (disjointBumpAt 0).pieces = 13 := rfl
        have h2 : (disjointBumpAt 1).pieces = 14 := rfl
        have h3 : ((disjointBumpAt 0).comp (disjointBumpAt 1)).pieces = 25 := by
          change (disjointBumpChain 1).eval.pieces = 25
          rw [disjointBumpChain_eval]; simp [PAHomeo.pieces, repeatUnitBump12_len]
        change (if ((disjointBumpAt 0).comp (disjointBumpAt 1)).pieces ≤
            max (disjointBumpAt 0).pieces (disjointBumpAt 1).pieces + 8 then max 0 0
          else if ((disjointBumpAt 0).comp (disjointBumpAt 1)).pieces ≤
            (disjointBumpAt 0).pieces + (disjointBumpAt 1).pieces + 0 then (if 0 = 0 then 0 + 1 else max 0 0)
          else max 0 0 + 1) = 1
        rw [h1, h2, h3]; decide
      | succ k' =>
        have hprev := ih (by omega)
        unfold disjointBumpChain QuotDeriv.ddStrahler
        dsimp only; rw [hprev]
        have h1 : (disjointBumpChain (k' + 1)).eval.pieces = 12 * (k' + 2) + 1 := by
          rw [disjointBumpChain_eval]; simp [PAHomeo.pieces, repeatUnitBump12_len]
        have h2 : (disjointBumpAt (k' + 2)).pieces = 14 := rfl
        have h3 : ((disjointBumpChain (k' + 1)).eval.comp (disjointBumpAt (k' + 2))).pieces = 12 * (k' + 3) + 1 := by
          change (disjointBumpChain (k' + 2)).eval.pieces = 12 * (k' + 3) + 1
          rw [disjointBumpChain_eval]; simp [PAHomeo.pieces, repeatUnitBump12_len]
        change (if ((disjointBumpChain (k' + 1)).eval.comp (disjointBumpAt (k' + 2))).pieces ≤
            max (disjointBumpChain (k' + 1)).eval.pieces (disjointBumpAt (k' + 2)).pieces + 8 then max 1 0
          else if ((disjointBumpChain (k' + 1)).eval.comp (disjointBumpAt (k' + 2))).pieces ≤
            (disjointBumpChain (k' + 1)).eval.pieces + (disjointBumpAt (k' + 2)).pieces + 0 then
            (if 1 = 0 then 1 + 1 else max 1 0)
          else max 1 0 + 1) = 1
        rw [h1, h2, h3, if_neg (by omega), if_pos (by omega)]; rfl
  exact ⟨hmul m, hst m hm⟩

theorem theorem_operational_ls10_hierSegSLP_strahler_detPolyRAM
    (M : GlobalCompMeasure) (delta C B n u K maxR : Nat)
    (hid : M.mu PAHomeo.id ≤ B) (hxg : M.mu PAHomeo.xGen ≤ B) (hxi : M.mu PAHomeo.xInv ≤ B)
    (realize : ∀ f : PAHomeo, { H : HierSegSLP // H.toPA = f ∧ H.nodeBound ≤ M.mu f ∧ H.compile.maxReps ≤ maxR })
    (t : UTTerm) (withNfrc : Bool)
    (netU : LS10Net SymDag) (decs : List LS10Decision)
    (htrace :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs))
    (hh0 :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      netMaxHeight (ls10CompileNet ops t withNfrc) ≤ 22 * n)
    (hst : netMaxDDStrahler M delta C netU ≤ K) :
    let A := max (max B delta) (max C 2)
    let polySize := A * (22 * (n + u) + 1) ^ (K + 1) * (2 * M.c_comp) ^ K
    let perEvalCost := 4 * polySize * (log2Nat (maxR + 1) + 2) + 1
    ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
    (∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      let G := (realize d.toPA).val.compile
      G.toPA = d.toPA ∧
      (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
      G.size ≤ polySize ∧
      G.totalEvalSteps ≤ perEvalCost) ∧
    (∀ (i j : Nat) (ni nj : LS10Node SymDag) (mp : LS10Port) (w : SymDag),
      ls10LookupNode netU.nodes i = some ni →
      ls10LookupNode netU.nodes j = some nj →
      ls10LookupMate netU.mates (.nd i, 0) = some (mp, w) →
      let Gw := (realize w.toPA).val.compile
      let Ga := (realize ni.wire.toPA).val.compile
      let Gb := (realize nj.wire.toPA).val.compile
      (evalSegSLP Gw (evalSegSLP Ga DyadPos.one) == evalSegSLP Gb DyadPos.one) =
      (w.toPA.evalPt (ni.wire.toPA.evalPt DyadPos.one) == nj.wire.toPA.evalPt DyadPos.one) ∧
      Gw.totalEvalSteps + Ga.totalEvalSteps + Gb.totalEvalSteps ≤ 3 * perEvalCost) := by
  dsimp only at htrace hh0 ⊢
  let rSimple : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f } := fun f =>
    ⟨(realize f).val.compile, by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩
  let ops := realizedSymWireOps rSimple
  let A := max (max B delta) (max C 2)
  let polySize := A * (22 * (n + u) + 1) ^ (K + 1) * (2 * M.c_comp) ^ K
  let perEvalCost := 4 * polySize * (log2Nat (maxR + 1) + 2) + 1
  have hbisim := theorem_ls10_wireHom_bisimulation ops paWireOps SymDag.toPA (realizedSymWireHom rSimple)
  have href : ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) := by
    rw [← hbisim.1 t withNfrc, ← hbisim.2.2 u (ls10CompileNet ops t withNfrc), htrace]; rfl
  have htr_inv := theorem_ls10_trace_height_and_atoms_bound (fun d x => evalSegSLP (rSimple d.toPA).val x)
  have hbase0 : netAllBaseAtoms (ls10CompileNet ops t withNfrc) := htr_inv.1 t withNfrc
  have hrun_inv := htr_inv.2.2 u (ls10CompileNet ops t withNfrc) netU decs hbase0 htrace
  have hH_le : netMaxHeight netU ≤ 22 * (n + u) := by
    have h1 := hrun_inv.1; dsimp only [ops, rSimple] at h1; rw [Nat.mul_add]; omega
  have hH_iff := (netMaxHeight_le_iff netU (22 * (n + u))).mp hH_le
  have hS_iff := (netMaxDDStrahler_le_iff M delta C netU K).mp hst
  have hwire : ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      let G := (realize d.toPA).val.compile
      G.toPA = d.toPA ∧
      (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
      G.size ≤ polySize ∧
      G.totalEvalSteps ≤ perEvalCost := by
    intro d hd
    have hprops : d.height ≤ 22 * (n + u) ∧ d.allBaseAtoms ∧ d.ddStrahler M delta C ≤ K := by
      rcases hd with ⟨nd, hnd, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨hH_iff.1 nd hnd, hrun_inv.2.1 nd hnd, hS_iff.1 nd hnd⟩
      · exact ⟨hH_iff.2 e he, hrun_inv.2.2 e he, hS_iff.2 e he⟩
    dsimp only
    let H := (realize d.toPA).val
    let G := H.compile
    have hHsnd := theorem_hierSegSLP_compile_sound H
    have hGpa : G.toPA = d.toPA := by rw [hHsnd.2.1, (realize d.toPA).property.1]
    have hGsz : G.size ≤ M.mu d.toPA := Nat.le_trans hHsnd.2.2.1 (realize d.toPA).property.2.1
    have hGmr : G.maxReps ≤ maxR := (realize d.toPA).property.2.2
    have hat : d.toQuotDeriv.allAtomsBoundedG M B :=
      SymDag.allBaseAtoms_atomsBoundedG M B hid hxg hxi d hprops.2.1
    have hst_bd := theorem_strahler_subadditive_poly_bound M delta C B d.toQuotDeriv hat
    have hR_pos : 1 ≤ 2 * M.c_comp := by have := M.hc_pos; omega
    have hpow_h : (d.height + 1) ^ (d.ddStrahler M delta C + 1) ≤ (22 * (n + u) + 1) ^ (K + 1) :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow_r : (2 * M.c_comp) ^ (d.ddStrahler M delta C) ≤ (2 * M.c_comp) ^ K :=
      Nat.pow_le_pow_right hR_pos hprops.2.2
    have hsz_poly : G.size ≤ polySize :=
      Nat.le_trans hGsz (Nat.le_trans hst_bd (Nat.mul_le_mul (Nat.mul_le_mul_left A hpow_h) hpow_r))
    have hev_cost := theorem_evalSegSLP_polyram_cost G
    have hlog_mr : log2Nat (G.maxReps + 1) + 2 ≤ log2Nat (maxR + 1) + 2 :=
      Nat.add_le_add_right (log2Nat_mono (Nat.add_le_add_right hGmr 1)) 2
    have hsteps : G.totalEvalSteps ≤ perEvalCost := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz_poly) hlog_mr
      dsimp only [perEvalCost]; omega
    exact ⟨hGpa, fun x => by rw [theorem_evalSegSLP_sound, hGpa], hsz_poly, hsteps⟩
  refine ⟨href, hwire, fun i j ni nj mp w hni hnj hmw => ?_⟩
  have h1 := hwire w (Or.inr ⟨((.nd i, 0), mp, w), mem_of_lookupMate hmw, rfl⟩)
  have h2 := hwire ni.wire (Or.inl ⟨ni, mem_of_lookupNode hni, rfl⟩)
  have h3 := hwire nj.wire (Or.inl ⟨nj, mem_of_lookupNode hnj, rfl⟩)
  dsimp only [A, perEvalCost, polySize] at h1 h2 h3 ⊢
  refine ⟨?_, by omega⟩
  rw [h2.2.1 DyadPos.one, h1.2.1 (ni.wire.toPA.evalPt DyadPos.one), h3.2.1 DyadPos.one]

-- =============================================================================
-- 6D. Pure-Kernel Closed-UTLC Two-Large-`[F, F]` Witness Certification!
-- =============================================================================

def isFFWire (f : PAHomeo) : Bool :=
  (headSlope f.segs == 0) && ((segsDelta f.segs).num == 0)

structure TrackedPAWire where
  pa          : PAHomeo
  ddRawD8     : Nat
  ddRawD18    : Nat
  ddRawSup    : Nat
  maxFFDelta  : Nat
  maxMinFF    : Nat

def TrackedPAWire.id : TrackedPAWire := ⟨PAHomeo.id, 0, 0, 0, 0, 0⟩
def TrackedPAWire.xGen : TrackedPAWire := ⟨PAHomeo.xGen, 0, 0, 0, 0, 0⟩
def TrackedPAWire.xInv : TrackedPAWire := ⟨PAHomeo.xInv, 0, 0, 0, 0, 0⟩
def TrackedPAWire.inv (w : TrackedPAWire) : TrackedPAWire := { w with pa := w.pa.inv }
def TrackedPAWire.lift (w : TrackedPAWire) : TrackedPAWire := { w with pa := w.pa.lift }

def TrackedPAWire.comp (w1 w2 : TrackedPAWire) : TrackedPAWire :=
  let out := w1.pa.comp w2.pa
  let p1 := w1.pa.pieces
  let p2 := w2.pa.pieces
  let po := out.pieces
  let pm := max p1 p2
  let inc8 := if po > pm + 8 then 1 else 0
  let inc18 := if po > pm + 18 then 1 else 0
  let incSup := if po > p1 + p2 then 1 else 0
  let bothFF := isFFWire w1.pa && isFFWire w2.pa && isFFWire out
  let deltaFF := if bothFF && po > pm then po - pm else 0
  let minFF := if bothFF && po > pm then min p1 p2 else 0
  { pa := out
    ddRawD8 := max w1.ddRawD8 w2.ddRawD8 + inc8
    ddRawD18 := max w1.ddRawD18 w2.ddRawD18 + inc18
    ddRawSup := max w1.ddRawSup w2.ddRawSup + incSup
    maxFFDelta := max (max w1.maxFFDelta w2.maxFFDelta) deltaFF
    maxMinFF := max (max w1.maxMinFF w2.maxMinFF) minFF }

def trackedPAWireOps : WireOps TrackedPAWire where
  wId     := TrackedPAWire.id
  wXGen   := TrackedPAWire.xGen
  wXInv   := TrackedPAWire.xInv
  wInv    := TrackedPAWire.inv
  wLift   := TrackedPAWire.lift
  wComp   := TrackedPAWire.comp
  wEvalPt := fun w x => w.pa.evalPt x

theorem trackedPAWireHom : WireHom trackedPAWireOps paWireOps TrackedPAWire.pa where
  map_id     := rfl
  map_xGen   := rfl
  map_xInv   := rfl
  map_inv    := fun _ => rfl
  map_lift   := fun _ => rfl
  map_comp   := fun _ _ => rfl
  map_evalPt := fun _ _ => rfl

def utCoreUA : UTTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.lam (.var 1))))

def utCoreUB : UTTerm :=
  .app (.lam (.app (.var 0) (.var 0)))
       (.lam (.app (.var 0) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 2))))))

def utSwapApp : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))

def utUA : UTTerm :=
  .lam (.app (.app utCoreUA (.app utSwapApp (.var 0))) utI)

def utUB : UTTerm :=
  .lam (.app (.app utCoreUB (.app utSwapApp (.var 0))) utI)

def utKI3 : UTTerm :=
  .app (.lam (.app (.lam (.app (.lam (.lam (.var 0))) utI)) utI)) utI

def utSeqApp : List UTTerm → UTTerm → UTTerm
  | [], arg => arg
  | f :: fs, arg => .app f (utSeqApp fs arg)

def utMakeGadget (bits : List Bool) (core : UTTerm) : UTTerm :=
  let bc := utSeqApp (bits.map (fun b => if b then utUB else utUA)) core
  .lam (.app (.app bc (.app utSwapApp (.var 0))) utI)

def utG0b : UTTerm := utMakeGadget [] utCoreUB
def utG1a : UTTerm := utMakeGadget [false] utCoreUA
def utG1c : UTTerm := utMakeGadget [false] utCoreUB
def utG3b : UTTerm := utMakeGadget [false, true, false] utCoreUB
def utG4a : UTTerm := utMakeGadget [false, true, false, true] utCoreUA

def utTwoLargeFFWitnessD8 : UTTerm := utSeqApp [utG0b, utG1c, utG1a] utKI3
def utTwoLargeFFWitnessD18 : UTTerm := utSeqApp [utG4a, utG3b, utG4a] utKI3

def runTrackedSummary (t : UTTerm) (withNfrc : Bool) (steps : Nat) :
    Option (Bool × Nat × Nat × Nat × Nat) :=
  match ls10Run trackedPAWireOps steps (ls10CompileNet trackedPAWireOps t withNfrc) with
  | none => none
  | some (net, _) =>
    let allW : List TrackedPAWire := net.nodes.map (·.wire) ++ net.mates.map (·.2.2)
    let mD8 := allW.foldl (fun acc w => max acc w.ddRawD8) 0
    let mSup := allW.foldl (fun acc w => max acc w.ddRawSup) 0
    let mFFd := allW.foldl (fun acc w => max acc w.maxFFDelta) 0
    let mMin := allW.foldl (fun acc w => max acc w.maxMinFF) 0
    some (net.todo.isEmpty, mD8, mSup, mFFd, mMin)

/-- Exact Assault A Two-Large-`[F, F]` `PAHomeo` wire pairs extracted from halting closed-UTLC `LS10` runs:
    - `ffD8`: from `utTwoLargeFFWitnessD8 = g0b_g1c_g1a_KI3` (`P_raw = (13, 12) -> 22`, `Δ = +9 > 8`, BOTH `[F, F]`)
    - `ffD18`: from `utTwoLargeFFWitnessD18 = g4a_g3b_g4a_KI3` (`P_raw = (29, 36) -> 56`, `Δ = +20 > 18`, BOTH `[F, F]`) -/
def ffD8_w1Segs : List Seg :=
  [⟨⟨0, -4⟩, 0⟩, ⟨⟨0, -4⟩, 1⟩, ⟨⟨0, -3⟩, -1⟩, ⟨⟨0, -4⟩, 0⟩, ⟨⟨0, -5⟩, 1⟩, ⟨⟨1, -4⟩, 2⟩,
   ⟨⟨0, -4⟩, 1⟩, ⟨⟨0, -5⟩, 2⟩, ⟨⟨0, -5⟩, 0⟩, ⟨⟨0, -5⟩, -1⟩, ⟨⟨2, -4⟩, -2⟩, ⟨⟨0, 0⟩, -1⟩]

def ffD8_w2Segs : List Seg :=
  [⟨⟨0, -3⟩, 0⟩, ⟨⟨0, -2⟩, -1⟩, ⟨⟨0, -5⟩, 1⟩, ⟨⟨0, -6⟩, 2⟩, ⟨⟨2, -6⟩, 3⟩, ⟨⟨0, -4⟩, 1⟩,
   ⟨⟨0, -4⟩, 2⟩, ⟨⟨0, -5⟩, 0⟩, ⟨⟨0, -5⟩, -1⟩, ⟨⟨2, -4⟩, -2⟩, ⟨⟨0, 0⟩, -1⟩]

def ffD18_w1Segs : List Seg :=
  [⟨⟨0, -5⟩, 0⟩, ⟨⟨0, -4⟩, -1⟩, ⟨⟨0, -5⟩, 0⟩, ⟨⟨1, -4⟩, -2⟩, ⟨⟨0, -5⟩, -1⟩, ⟨⟨0, -5⟩, 0⟩,
   ⟨⟨0, -6⟩, -2⟩, ⟨⟨0, -7⟩, -1⟩, ⟨⟨1, -7⟩, 0⟩, ⟨⟨0, -6⟩, 1⟩, ⟨⟨0, -6⟩, 2⟩, ⟨⟨0, -7⟩, 3⟩,
   ⟨⟨2, -7⟩, 4⟩, ⟨⟨0, -6⟩, 2⟩, ⟨⟨0, -6⟩, 3⟩, ⟨⟨0, -6⟩, 2⟩, ⟨⟨0, -6⟩, 3⟩, ⟨⟨0, -7⟩, 2⟩,
   ⟨⟨0, -7⟩, 1⟩, ⟨⟨0, -6⟩, 0⟩, ⟨⟨0, -9⟩, 2⟩, ⟨⟨0, -9⟩, 1⟩, ⟨⟨1, -8⟩, 0⟩, ⟨⟨0, -6⟩, -1⟩,
   ⟨⟨0, -5⟩, -2⟩, ⟨⟨0, -5⟩, -3⟩, ⟨⟨2, -4⟩, -4⟩, ⟨⟨0, 0⟩, -1⟩]

def ffD18_w2Segs : List Seg :=
  [⟨⟨0, -5⟩, 0⟩, ⟨⟨0, -5⟩, -2⟩, ⟨⟨1, -4⟩, -3⟩, ⟨⟨0, -3⟩, -2⟩, ⟨⟨0, -6⟩, -3⟩, ⟨⟨0, -7⟩, -2⟩,
   ⟨⟨1, -7⟩, -1⟩, ⟨⟨0, -5⟩, 0⟩, ⟨⟨0, -7⟩, 1⟩, ⟨⟨0, -7⟩, 2⟩, ⟨⟨0, -8⟩, 0⟩, ⟨⟨0, -9⟩, 1⟩,
   ⟨⟨1, -9⟩, 2⟩, ⟨⟨0, -8⟩, 3⟩, ⟨⟨0, -8⟩, 4⟩, ⟨⟨0, -9⟩, 5⟩, ⟨⟨2, -9⟩, 6⟩, ⟨⟨0, -6⟩, 1⟩,
   ⟨⟨0, -8⟩, 3⟩, ⟨⟨1, -8⟩, 4⟩, ⟨⟨0, -6⟩, 3⟩, ⟨⟨0, -10⟩, 4⟩, ⟨⟨0, -10⟩, 3⟩, ⟨⟨1, -9⟩, 2⟩,
   ⟨⟨0, -6⟩, 1⟩, ⟨⟨0, -7⟩, 0⟩, ⟨⟨0, -6⟩, -1⟩, ⟨⟨0, -9⟩, 1⟩, ⟨⟨0, -9⟩, 0⟩, ⟨⟨1, -8⟩, -1⟩,
   ⟨⟨0, -6⟩, -2⟩, ⟨⟨0, -5⟩, -3⟩, ⟨⟨0, -5⟩, -4⟩, ⟨⟨2, -4⟩, -5⟩, ⟨⟨0, 0⟩, -1⟩]

def ffD8_w1 : PAHomeo := ⟨simplifySegs ffD8_w1Segs, simplifySegs_canonical _⟩
def ffD8_w2 : PAHomeo := ⟨simplifySegs ffD8_w2Segs, simplifySegs_canonical _⟩
def ffD18_w1 : PAHomeo := ⟨simplifySegs ffD18_w1Segs, simplifySegs_canonical _⟩
def ffD18_w2 : PAHomeo := ⟨simplifySegs ffD18_w2Segs, simplifySegs_canonical _⟩

def utAppUA_I : UTTerm := .app utUA utI

/-- Pure-kernel summary of `utAppUA_I` (`52` steps): `(halted, rootIsFF, rootPieces, maxDDRawSup)`. -/
def runUAISummary : Option (Bool × Bool × Nat × Nat) :=
  match ls10Run trackedPAWireOps 52 (ls10CompileNet trackedPAWireOps utAppUA_I false) with
  | none => none
  | some (net, _) =>
    let allW : List TrackedPAWire := net.nodes.map (·.wire) ++ net.mates.map (·.2.2)
    let mSup := allW.foldl (fun acc w => max acc w.ddRawSup) 0
    match ls10LookupMate net.mates (.root, 0) with
    | none => none
    | some (_, rw) => some (net.todo.isEmpty, isFFWire rw.pa, rw.pa.pieces, mSup)

set_option maxRecDepth 16384 in
theorem theorem_two_large_ff_closed_utlc_kernel_witness :
    -- (1) Closedness & exact AST sizes of our Assault A closed-UTLC witnesses
    utAppUA_I.isClosed = true ∧
    utTwoLargeFFWitnessD8.isClosed = true ∧
    utTwoLargeFFWitnessD18.isClosed = true ∧
    utTwoLargeFFWitnessD8.astSize = 141 ∧
    utTwoLargeFFWitnessD18.astSize = 372 ∧
    -- (2) Pure-kernel 52-step closed-UTLC `LS10` execution of `utUA I` producing exact `[F, F]` generator (`P_raw = 7`, `dd_raw_superadd = 0`)!
    runUAISummary = some (true, true, 7, 0) ∧
    (∃ netU decs,
      ls10Run paWireOps 52 (ls10CompileNet paWireOps utAppUA_I false) = some (netU, decs) ∧
      netU.todo.isEmpty = true) ∧
    -- (3) Pure-kernel certification of the extracted `g0b_g1c_g1a_KI3` BOTH-`[F, F]` collision breaking `dd_raw_mul_d8 = 0` (`(13, 12) -> 22`, `+9 > 8`)!
    (isFFWire ffD8_w1 = true ∧ isFFWire ffD8_w2 = true ∧ isFFWire (ffD8_w1.comp ffD8_w2) = true ∧
     ffD8_w1.pieces = 13 ∧ ffD8_w2.pieces = 12 ∧ (ffD8_w1.comp ffD8_w2).pieces = 22 ∧
     (QuotDeriv.comp (.atom ffD8_w1) (.atom ffD8_w2)).ddMulG rawPieceMeasure 8 = 1 ∧
     (QuotDeriv.comp (.atom ffD8_w1) (.atom ffD8_w2)).ddSuperAdd rawPieceMeasure 0 = 0 ∧
     (QuotDeriv.comp (.atom ffD8_w1) (.atom ffD8_w2)).ddStrahler rawPieceMeasure 8 0 = 1) ∧
    -- (4) Pure-kernel certification of the extracted `g4a_g3b_g4a_KI3` BOTH-`[F, F]` collision breaking `dd_raw_mul_d18 = 0` (`(29, 36) -> 56`, `+20 > 18`)!
    (isFFWire ffD18_w1 = true ∧ isFFWire ffD18_w2 = true ∧ isFFWire (ffD18_w1.comp ffD18_w2) = true ∧
     ffD18_w1.pieces = 29 ∧ ffD18_w2.pieces = 36 ∧ (ffD18_w1.comp ffD18_w2).pieces = 56 ∧
     (QuotDeriv.comp (.atom ffD18_w1) (.atom ffD18_w2)).ddMulG rawPieceMeasure 18 = 1 ∧
     (QuotDeriv.comp (.atom ffD18_w1) (.atom ffD18_w2)).ddSuperAdd rawPieceMeasure 0 = 0 ∧
     (QuotDeriv.comp (.atom ffD18_w1) (.atom ffD18_w2)).ddStrahler rawPieceMeasure 18 0 = 1) := by
  have hua : runUAISummary = some (true, true, 7, 0) := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, hua, ?_,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  unfold runUAISummary at hua
  cases htr : ls10Run trackedPAWireOps 52 (ls10CompileNet trackedPAWireOps utAppUA_I false) with
  | none => rw [htr] at hua; cases hua
  | some p =>
    rcases p with ⟨netT, decs⟩
    rw [htr] at hua; dsimp only at hua
    cases hm : ls10LookupMate netT.mates (.root, 0) with
    | none => rw [hm] at hua; cases hua
    | some rw =>
      rw [hm] at hua; dsimp only at hua
      injection hua with hpair
      have htodo : netT.todo.isEmpty = true := congrArg Prod.fst hpair
      have hbisim := theorem_ls10_wireHom_bisimulation trackedPAWireOps paWireOps TrackedPAWire.pa trackedPAWireHom
      have href : ls10Run paWireOps 52 (ls10CompileNet paWireOps utAppUA_I false) =
          some (netT.mapW TrackedPAWire.pa, decs) := by
        rw [← hbisim.1 utAppUA_I false,
            ← hbisim.2.2 52 (ls10CompileNet trackedPAWireOps utAppUA_I false), htr]
        rfl
      exact ⟨netT.mapW TrackedPAWire.pa, decs, href, htodo⟩

-- =============================================================================
-- 6E. Grand Track 54B Master Capstone Theorem (ZERO `Classical.choice` — `[propext, Quot.sound]` ONLY!)
-- =============================================================================

theorem track54b_hier_segslp_and_double_large_ff_master :
    -- (1) Splice-preserving `.affineRepeat` `O(1)` overhead & `HierSegSLP` soundness
    (∀ (G_R G_B : SegSLP) (a b : Int) (k i : Nat) (hi : i < k),
      (G_R.splicePeriodic G_B k i hi).size = G_R.size + G_B.size + 4 ∧
      (G_R.spliceAffineRepeat G_B a b k i hi).size = G_R.size + G_B.size + 5 ∧
      (∀ H : HierSegSLP, H.compile.toPA = H.toPA ∧ H.compile.size ≤ H.nodeBound)) ∧
    -- (2) Unconditional `P_raw` subadditivity, `dd_raw_superadd = 0`, & monotonic splice-bounded iff
    ((∀ h g : PAHomeo, (h.comp g).pieces ≤ h.pieces + g.pieces - 1) ∧
     (∀ d : SymDag, d.ddSuperAdd rawPieceMeasure 0 = 0) ∧
     (∀ (M : GlobalCompMeasure) (C : Nat),
       (∀ f g : PAHomeo, M.mu (f.comp g) ≤ M.mu f + M.mu g + C) ↔ (∀ d : SymDag, d.ddSuperAdd M C = 0))) ∧
    -- (3) Infinite-family `ddMul = m` vs `ddStrahler = 1` separation
    (∀ m : Nat, 1 ≤ m →
      (disjointBumpChain m).ddMulG rawPieceMeasure 8 = m ∧
      (disjointBumpChain m).ddStrahler rawPieceMeasure 8 0 = 1) ∧
    -- (4) Strahler subadditive `HierSegSLP` ⇒ operational `LS10` `DetPolyRAM(n + u)`
    (∀ (M : GlobalCompMeasure) (delta C B n u K maxR : Nat),
      M.mu PAHomeo.id ≤ B → M.mu PAHomeo.xGen ≤ B → M.mu PAHomeo.xInv ≤ B →
      ∀ (realize : ∀ f : PAHomeo, { H : HierSegSLP // H.toPA = f ∧ H.nodeBound ≤ M.mu f ∧ H.compile.maxReps ≤ maxR })
        (t : UTTerm) (withNfrc : Bool) (netU : LS10Net SymDag) (decs : List LS10Decision),
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs) →
      netMaxHeight (ls10CompileNet ops t withNfrc) ≤ 22 * n →
      netMaxDDStrahler M delta C netU ≤ K →
      let A := max (max B delta) (max C 2)
      let polySize := A * (22 * (n + u) + 1) ^ (K + 1) * (2 * M.c_comp) ^ K
      let perEvalCost := 4 * polySize * (log2Nat (maxR + 1) + 2) + 1
      ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
      (∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
        (realize d.toPA).val.compile.size ≤ polySize ∧ (realize d.toPA).val.compile.totalEvalSteps ≤ perEvalCost)) ∧
    -- (5) Pure-kernel closed-UTLC `LS10` `[F, F]` generator (`utUA I`, 52 steps) & BOTH-`[F, F]` Two-Large collision witnesses breaking `dd_raw_mul_d8 = 0` (`(13,12)->22`) and `dd_raw_mul_d18 = 0` (`(29,36)->56`)!
    (utTwoLargeFFWitnessD8.isClosed = true ∧
     utTwoLargeFFWitnessD18.isClosed = true ∧
     runUAISummary = some (true, true, 7, 0) ∧
     (QuotDeriv.comp (.atom ffD8_w1) (.atom ffD8_w2)).ddMulG rawPieceMeasure 8 = 1 ∧
     (QuotDeriv.comp (.atom ffD18_w1) (.atom ffD18_w2)).ddMulG rawPieceMeasure 18 = 1) := by
  refine ⟨fun G_R G_B a b k i hi =>
            ⟨SegSLP.splicePeriodic_size G_R G_B k i hi,
             SegSLP.spliceAffineRepeat_size G_R G_B a b k i hi,
             fun H => ⟨(theorem_hierSegSLP_compile_sound H).2.1, (theorem_hierSegSLP_compile_sound H).2.2.1⟩⟩,
          ⟨theorem_ls10_raw_piece_subadditive_and_dd_raw_superadd_zero.1,
           theorem_ls10_raw_piece_subadditive_and_dd_raw_superadd_zero.2.1,
           theorem_splice_bounded_iff_ddSuperAdd_zero⟩,
          theorem_ddStrahler_linear_chain_separation,
          fun M delta C B n u K maxR hid hxg hxi realize t withNfrc netU decs htr hh0 hst => ?_,
          ⟨theorem_two_large_ff_closed_utlc_kernel_witness.2.1,
           theorem_two_large_ff_closed_utlc_kernel_witness.2.2.1,
           theorem_two_large_ff_closed_utlc_kernel_witness.2.2.2.2.2.1,
           theorem_two_large_ff_closed_utlc_kernel_witness.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1,
           theorem_two_large_ff_closed_utlc_kernel_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  have hcap := theorem_operational_ls10_hierSegSLP_strahler_detPolyRAM M delta C B n u K maxR
    hid hxg hxi realize t withNfrc netU decs htr hh0 hst
  exact ⟨hcap.1, fun d hd => ⟨(hcap.2.1 d hd).2.2.1, (hcap.2.1 d hd).2.2.2⟩⟩

-- =============================================================================
-- PART 7: Two-Tier `[F, F]`-Quotiented Strahler Depth (`DetPolyRAM`, `DetSubQuasiPolyRAM`,
--         `DetQuasiPolyRAM`), DAG No-Shared-Amplification Strahler Bound & Sharpness,
--         and Pure-Kernel Balanced/Shared Siege Witnesses (100% ZERO `Classical.choice`!)
-- =============================================================================

-- =============================================================================
-- 7A. Two-Tier `[F, F]`-Quotiented Strahler Framework & Complexity Trichotomy
-- =============================================================================

/-- Two-tier `[F, F]`-quotiented compression measure cleanly separating:
    - **Tier 1** (non-`[F, F]` affine-shift / `ab`-quotient overhead `c_tier1`, pure-shift
      multiplication `delta_shift`, and `.affineRepeat` self-squaring `delta_sq` -> `O(1)` rules,
      `+0` Strahler depth!), from
    - **Tier 2** (genuine `[F, F]`-quotient core complexity `muFF`, whose balanced Strahler doublings
      are tracked by `ddStrahlerTwoTier` WITHOUT unsoundly zeroing depth on `ab != (0, 0)`!). -/
structure TwoTierFFMeasure where
  mu           : PAHomeo → Nat
  muFF         : PAHomeo → Nat
  c_comp       : Nat
  c_tier1      : Nat
  delta_shift  : Nat
  delta_sq     : Nat
  hc_pos       : 1 ≤ c_comp
  hmu_pos      : ∀ f, 1 ≤ mu f
  hmuFF_pos    : ∀ f, 1 ≤ muFF f
  hreconstruct : ∀ f, mu f ≤ muFF f + c_tier1
  hcore_inv    : ∀ f, muFF f.inv ≤ muFF f + 1
  hcore_lift   : ∀ f, muFF f.lift ≤ muFF f + 2
  hcore_comp   : ∀ h g, muFF (h.comp g) ≤ c_comp * (muFF h + muFF g)
  hself_sq     : ∀ f, muFF (f.comp f) ≤ muFF f + delta_sq
  hshift_left  : ∀ s f, muFF s ≤ delta_shift → muFF (s.comp f) ≤ muFF f + delta_shift
  hshift_right : ∀ f s, muFF s ≤ delta_shift → muFF (f.comp s) ≤ muFF f + delta_shift

def TwoTierFFMeasure.coreMeasure (T : TwoTierFFMeasure) : GlobalCompMeasure where
  mu      := T.muFF
  c_comp  := T.c_comp
  hc_pos  := T.hc_pos
  hmu_pos := T.hmuFF_pos
  hinv    := T.hcore_inv
  hlift   := T.hcore_lift
  hcomp   := T.hcore_comp

def TwoTierFFMeasure.effDelta (T : TwoTierFFMeasure) (delta : Nat) : Nat :=
  max delta (max T.delta_sq T.delta_shift)

/-- Sound Two-Tier `[F, F]`-Quotiented Strahler Depth `ddStrahlerTwoTier`:
    - Tier 1 (pure shift, small-`delta`, or `.affineRepeat` self-squaring `t1.eval = t2.eval`): `+0`!
    - Tier 2 (subadditive `[F, F]`-quotient merge): increments ONLY on balanced `s1 = s2`!
    - Tier 2 (superadditive `[F, F]`-quotient jump): `max s1 s2 + 1`. -/
def QuotDeriv.ddStrahlerTwoTier (T : TwoTierFFMeasure) (delta C : Nat) : QuotDeriv → Nat
  | .atom _ => 0
  | .inv t => t.ddStrahlerTwoTier T delta C
  | .lift t => t.ddStrahlerTwoTier T delta C
  | .comp t1 t2 =>
    let s1 := t1.ddStrahlerTwoTier T delta C
    let s2 := t2.ddStrahlerTwoTier T delta C
    let dEff := T.effDelta delta
    if t1.eval.segs == t2.eval.segs then
      max s1 s2
    else if T.muFF (t1.eval.comp t2.eval) ≤ max (T.muFF t1.eval) (T.muFF t2.eval) + dEff then
      max s1 s2
    else if T.muFF (t1.eval.comp t2.eval) ≤ T.muFF t1.eval + T.muFF t2.eval + C then
      if s1 = s2 then s1 + 1 else max s1 s2
    else
      max s1 s2 + 1

def SymDag.ddStrahlerTwoTier (T : TwoTierFFMeasure) (delta C : Nat) (d : SymDag) : Nat :=
  d.toQuotDeriv.ddStrahlerTwoTier T delta C

def netMaxDDStrahlerTwoTier (T : TwoTierFFMeasure) (delta C : Nat) (net : LS10Net SymDag) : Nat :=
  max (net.nodes.foldl (fun acc nd => max acc (nd.wire.ddStrahlerTwoTier T delta C)) 0)
      (net.mates.foldl (fun acc e => max acc (e.2.2.ddStrahlerTwoTier T delta C)) 0)

theorem netMaxDDStrahlerTwoTier_le_iff (T : TwoTierFFMeasure) (delta C : Nat) (net : LS10Net SymDag) (K : Nat) :
    netMaxDDStrahlerTwoTier T delta C net ≤ K ↔
    (∀ nd ∈ net.nodes, nd.wire.ddStrahlerTwoTier T delta C ≤ K) ∧
    (∀ e ∈ net.mates, e.2.2.ddStrahlerTwoTier T delta C ≤ K) := by
  unfold netMaxDDStrahlerTwoTier
  have hfold : ∀ {α : Type} (l : List α) (f : α → Nat) (init : Nat),
      l.foldl (fun acc x => max acc (f x)) init ≤ K ↔ init ≤ K ∧ ∀ x ∈ l, f x ≤ K := by
    intro α l f; induction l with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init; simp only [List.foldl_cons, ih, Nat.max_le]
      constructor
      · rintro ⟨⟨hi, hy⟩, hys⟩
        exact ⟨hi, fun x hx => by cases hx with | head => exact hy | tail _ ht => exact hys x ht⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall y (List.Mem.head _)⟩, fun x hx => hall x (List.Mem.tail _ hx)⟩
  rw [Nat.max_le, hfold, hfold]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨Nat.zero_le K, h1⟩, ⟨Nat.zero_le K, h2⟩⟩

theorem theorem_ddStrahlerTwoTier_eq_core (T : TwoTierFFMeasure) (delta C : Nat) (t : QuotDeriv) :
    t.ddStrahlerTwoTier T delta C = t.ddStrahler T.coreMeasure (T.effDelta delta) C := by
  induction t with
  | atom _ => rfl
  | inv _ ih => exact ih
  | lift _ ih => exact ih
  | comp t1 t2 ih1 ih2 =>
    unfold QuotDeriv.ddStrahlerTwoTier QuotDeriv.ddStrahler
    rw [ih1, ih2]
    by_cases heq : (t1.eval.segs == t2.eval.segs) = true
    · rw [if_pos heq]
      have hpa : t1.eval = t2.eval := PAHomeo.ext (beq_iff_eq.mp heq)
      have hsq : T.coreMeasure.mu (t1.eval.comp t2.eval) ≤
          max (T.coreMeasure.mu t1.eval) (T.coreMeasure.mu t2.eval) + T.effDelta delta := by
        change T.muFF (t1.eval.comp t2.eval) ≤ max (T.muFF t1.eval) (T.muFF t2.eval) + T.effDelta delta
        rw [← hpa]
        have h1 := T.hself_sq t1.eval
        have h2 : T.delta_sq ≤ T.effDelta delta := by
          unfold TwoTierFFMeasure.effDelta
          exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        omega
      rw [if_pos hsq]
    · rw [if_neg heq]; rfl

def iterSelfSquareDeriv (f : PAHomeo) : Nat → QuotDeriv
  | 0 => .atom f
  | k + 1 => .comp (iterSelfSquareDeriv f k) (iterSelfSquareDeriv f k)

def shiftChainDeriv : List PAHomeo → PAHomeo → QuotDeriv
  | [], f => .atom f
  | s :: rest, f => .comp (.atom s) (shiftChainDeriv rest f)

theorem theorem_two_tier_self_square_and_shift_zero_strahler
    (T : TwoTierFFMeasure) (delta C : Nat) :
    (∀ (f : PAHomeo) (k : Nat), (iterSelfSquareDeriv f k).ddStrahlerTwoTier T delta C = 0) ∧
    (∀ (shifts : List PAHomeo) (f : PAHomeo),
      (∀ s ∈ shifts, T.muFF s ≤ T.delta_shift) →
      (shiftChainDeriv shifts f).ddStrahlerTwoTier T delta C = 0) := by
  constructor
  · intro f k; induction k with
    | zero => rfl
    | succ k ih =>
      unfold iterSelfSquareDeriv QuotDeriv.ddStrahlerTwoTier
      simp only [beq_self_eq_true, ↓reduceIte, ih, Nat.max_self]
  · intro shifts f hs
    induction shifts with
    | nil => rfl
    | cons s rest ih =>
      have hrec := ih (fun x hx => hs x (List.Mem.tail _ hx))
      have hs0 : T.muFF s ≤ T.delta_shift := hs s (List.Mem.head _)
      unfold shiftChainDeriv QuotDeriv.ddStrahlerTwoTier
      dsimp only [QuotDeriv.eval]
      rw [hrec]
      by_cases heq : (s.segs == (shiftChainDeriv rest f).eval.segs) = true
      · rw [if_pos heq]; rfl
      · have hf : (s.segs == (shiftChainDeriv rest f).eval.segs) = false := Bool.eq_false_iff.mpr heq
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have habs := T.hshift_left s (shiftChainDeriv rest f).eval hs0
        have hd : T.delta_shift ≤ T.effDelta delta := by
          unfold TwoTierFFMeasure.effDelta
          exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        have hle : T.muFF (s.comp (shiftChainDeriv rest f).eval) ≤
            max (T.muFF s) (T.muFF (shiftChainDeriv rest f).eval) + T.effDelta delta := by omega
        rw [if_pos hle]; rfl

theorem theorem_two_tier_ff_strahler_size_bound
    (T : TwoTierFFMeasure) (delta C B : Nat) (t : QuotDeriv)
    (hat : t.allAtomsBoundedG T.coreMeasure B) :
    let A := max (max B (T.effDelta delta)) (max C 2)
    let R := 2 * T.c_comp
    let s := t.ddStrahlerTwoTier T delta C
    T.mu t.eval ≤ A * (t.height + 1) ^ (s + 1) * R ^ s + T.c_tier1 := by
  dsimp only
  have h1 := T.hreconstruct t.eval
  have h2 := theorem_strahler_subadditive_poly_bound T.coreMeasure (T.effDelta delta) C B t hat
  rw [← theorem_ddStrahlerTwoTier_eq_core T delta C t] at h2
  exact Nat.le_trans h1 (Nat.add_le_add_right h2 T.c_tier1)

theorem log2Nat_le_of_pow2_le {k m : Nat} (h : 2 ^ k ≤ m) : k ≤ log2Nat m := by
  by_cases hlt : k ≤ log2Nat m
  · exact hlt
  · have hge : log2Nat m + 1 ≤ k := by omega
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
    have hgt := pow2_log2Nat_succ_gt m
    omega

theorem log2Nat_mul_add_le (a b : Nat) :
    log2Nat (a * b + 1) ≤ log2Nat (a + 1) + log2Nat (b + 1) + 2 := by
  have h1s : a + 1 ≤ 2 ^ (log2Nat (a + 1) + 1) := Nat.le_of_lt (pow2_log2Nat_succ_gt (a + 1))
  have h2s : b + 1 ≤ 2 ^ (log2Nat (b + 1) + 1) := Nat.le_of_lt (pow2_log2Nat_succ_gt (b + 1))
  have hprod : a * b + 1 ≤ (a + 1) * (b + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hprod2 : (a + 1) * (b + 1) ≤ 2 ^ (log2Nat (a + 1) + log2Nat (b + 1) + 2) := by
    have heq : log2Nat (a + 1) + log2Nat (b + 1) + 2 = (log2Nat (a + 1) + 1) + (log2Nat (b + 1) + 1) := by omega
    rw [heq, Nat.pow_add]; exact Nat.mul_le_mul h1s h2s
  have hfin := log2Nat_mono (Nat.le_trans hprod hprod2)
  rwa [log2Nat_pow2] at hfin

theorem theorem_strahler_exp_form_bound (N s R : Nat) :
    N ^ (s + 1) * R ^ s ≤ 2 ^ ((s + 1) * (log2Nat N + log2Nat R + 2)) := by
  have hN : N ^ (s + 1) ≤ 2 ^ ((s + 1) * (log2Nat N + 1)) := pow_le_pow2_log2 N (s + 1)
  have hR : R ^ s ≤ 2 ^ (s * (log2Nat R + 1)) := pow_le_pow2_log2 R s
  have hmul : N ^ (s + 1) * R ^ s ≤ 2 ^ ((s + 1) * (log2Nat N + 1) + s * (log2Nat R + 1)) := by
    rw [Nat.pow_add 2]; exact Nat.mul_le_mul hN hR
  have hexp : (s + 1) * (log2Nat N + 1) + s * (log2Nat R + 1) ≤
      (s + 1) * (log2Nat N + log2Nat R + 2) := by
    have h1 : s * (log2Nat R + 1) ≤ (s + 1) * (log2Nat R + 1) := Nat.mul_le_mul_right _ (Nat.le_succ s)
    have h2 : (s + 1) * (log2Nat N + 1) + (s + 1) * (log2Nat R + 1) =
        (s + 1) * (log2Nat N + log2Nat R + 2) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  exact Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)

private theorem mul_rearr_4 (a b c d : Nat) : a * b * (c * d) = a * c * b * d := by
  calc a * b * (c * d) = a * (b * (c * d)) := Nat.mul_assoc a b (c * d)
    _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
    _ = a * c * (b * d) := (Nat.mul_assoc a c (b * d)).symm
    _ = a * c * b * d := (Nat.mul_assoc (a * c) b d).symm

theorem theorem_quasipoly_arith_bound (n u s R c K : Nat)
    (hs : s ≤ c * log2Nat (n + u + 1) + K) :
    let L := log2Nat (n + u + 1) + 1
    let Q := (c + K + 1) * (log2Nat R + 9)
    (22 * (n + u) + 1) ^ (s + 1) * R ^ s ≤ 2 ^ (Q * L * L) := by
  dsimp only
  let L := log2Nat (n + u + 1) + 1
  have hN_le : 22 * (n + u) + 1 ≤ 32 * (n + u + 1) := by omega
  have hlogN : log2Nat (22 * (n + u) + 1) ≤ L + 5 := by
    have h1 : 32 * (n + u + 1) ≤ 2 ^ 5 * 2 ^ L :=
      Nat.mul_le_mul_left 32 (Nat.le_of_lt (pow2_log2Nat_succ_gt (n + u + 1)))
    rw [← Nat.pow_add] at h1
    have h2 := log2Nat_mono (Nat.le_trans hN_le h1)
    rw [log2Nat_pow2] at h2; omega
  have hs_le : s + 1 ≤ (c + K + 1) * L := by
    have h1 : c * log2Nat (n + u + 1) ≤ c * L := Nat.mul_le_mul_left c (by omega)
    have h2 : (K + 1) * 1 ≤ (K + 1) * L := Nat.mul_le_mul_left (K + 1) (by omega)
    have h3 : c * L + (K + 1) * L = (c + K + 1) * L := by
      rw [← Nat.add_mul, show c + (K + 1) = c + K + 1 by omega]
    omega
  have hbase : log2Nat (22 * (n + u) + 1) + log2Nat R + 2 ≤ (log2Nat R + 9) * L := by
    have h2 : (log2Nat R + 8) * 1 ≤ (log2Nat R + 8) * L := Nat.mul_le_mul_left _ (by omega)
    have h3 : (log2Nat R + 8) * L + L = (log2Nat R + 9) * L := by
      rw [show log2Nat R + 9 = (log2Nat R + 8) + 1 by omega, Nat.add_mul (log2Nat R + 8) 1 L, Nat.one_mul]
    omega
  have hstep := theorem_strahler_exp_form_bound (22 * (n + u) + 1) s R
  have hexp : (s + 1) * (log2Nat (22 * (n + u) + 1) + log2Nat R + 2) ≤
      (c + K + 1) * (log2Nat R + 9) * L * L := by
    have hm := Nat.mul_le_mul hs_le hbase
    rwa [mul_rearr_4] at hm
  exact Nat.le_trans hstep (Nat.pow_le_pow_right (by omega) hexp)

theorem theorem_subquasipoly_loglog_arith_bound (n u s R c K : Nat)
    (hs : s ≤ c * log2Nat (log2Nat (n + u + 1) + 1) + K) :
    let L := log2Nat (n + u + 1) + 1
    let LL := log2Nat L + 1
    let Q := (c + K + 1) * (log2Nat R + 9)
    (22 * (n + u) + 1) ^ (s + 1) * R ^ s ≤ 2 ^ (Q * LL * L) := by
  dsimp only
  let L := log2Nat (n + u + 1) + 1
  let LL := log2Nat L + 1
  have hN_le : 22 * (n + u) + 1 ≤ 32 * (n + u + 1) := by omega
  have hlogN : log2Nat (22 * (n + u) + 1) ≤ L + 5 := by
    have h1 : 32 * (n + u + 1) ≤ 2 ^ 5 * 2 ^ L :=
      Nat.mul_le_mul_left 32 (Nat.le_of_lt (pow2_log2Nat_succ_gt (n + u + 1)))
    rw [← Nat.pow_add] at h1
    have h2 := log2Nat_mono (Nat.le_trans hN_le h1)
    rw [log2Nat_pow2] at h2; omega
  have hs_le : s + 1 ≤ (c + K + 1) * LL := by
    have h1 : c * log2Nat (log2Nat (n + u + 1) + 1) ≤ c * LL :=
      Nat.mul_le_mul_left c (Nat.le_succ (log2Nat (log2Nat (n + u + 1) + 1)))
    have h2 : (K + 1) * 1 ≤ (K + 1) * LL := Nat.mul_le_mul_left (K + 1) (by omega)
    have h3 : c * LL + (K + 1) * LL = (c + K + 1) * LL := by
      rw [← Nat.add_mul, show c + (K + 1) = c + K + 1 by omega]
    omega
  have hbase : log2Nat (22 * (n + u) + 1) + log2Nat R + 2 ≤ (log2Nat R + 9) * L := by
    have h2 : (log2Nat R + 8) * 1 ≤ (log2Nat R + 8) * L := Nat.mul_le_mul_left _ (by omega)
    have h3 : (log2Nat R + 8) * L + L = (log2Nat R + 9) * L := by
      rw [show log2Nat R + 9 = (log2Nat R + 8) + 1 by omega, Nat.add_mul (log2Nat R + 8) 1 L, Nat.one_mul]
    omega
  have hstep := theorem_strahler_exp_form_bound (22 * (n + u) + 1) s R
  have hexp : (s + 1) * (log2Nat (22 * (n + u) + 1) + log2Nat R + 2) ≤
      (c + K + 1) * (log2Nat R + 9) * LL * L := by
    have hm := Nat.mul_le_mul hs_le hbase
    rwa [mul_rearr_4] at hm
  exact Nat.le_trans hstep (Nat.pow_le_pow_right (by omega) hexp)

theorem theorem_loglog_superpolynomial_separation (C0 d : Nat) :
    ∃ N : Nat, 2 ≤ N ∧ C0 * N ^ d < N ^ (log2Nat (log2Nat N)) := by
  let m := max (d + 2) (C0 + 2)
  let N := 2 ^ (2 ^ m)
  have hm2 : 2 ≤ m := by omega
  have h2m_ge : 4 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  have hN_ge : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlogN : log2Nat N = 2 ^ m := log2Nat_pow2 (2 ^ m)
  have hloglogN : log2Nat (log2Nat N) = m := by rw [hlogN, log2Nat_pow2 m]
  have hC0_lt_N : C0 < N := by
    have h1 : m < 2 ^ m := Nat.lt_pow_self (by omega : 1 < 2)
    have h2 : 2 ^ m < 2 ^ (2 ^ m) := Nat.lt_pow_self (by omega : 1 < 2)
    omega
  have hmul : C0 * N ^ d < N * N ^ d := Nat.mul_lt_mul_of_pos_right hC0_lt_N (Nat.pow_pos (by omega))
  have hpow_eq : N * N ^ d = N ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow_le : N ^ (d + 1) ≤ N ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨N, hN_ge, ?_⟩
  rw [hloglogN, ← hpow_eq] at *
  exact Nat.lt_of_lt_of_le hmul hpow_le

/-- **HEADLINE THEOREM #1 (`theorem_two_tier_ff_strahler_poly_and_quasipoly`)**:
    Unified Operational 10-Tag `LS10` Two-Tier `[F, F]`-Quotiented Strahler Capstone (ZERO `Classical.choice`!). -/
theorem theorem_two_tier_ff_strahler_poly_and_quasipoly
    (T : TwoTierFFMeasure) (delta C B n u maxR : Nat)
    (hid : T.muFF PAHomeo.id ≤ B) (hxg : T.muFF PAHomeo.xGen ≤ B) (hxi : T.muFF PAHomeo.xInv ≤ B)
    (realize : ∀ f : PAHomeo, { H : HierSegSLP // H.toPA = f ∧ H.nodeBound ≤ T.mu f ∧ H.compile.maxReps ≤ maxR })
    (t : UTTerm) (withNfrc : Bool)
    (netU : LS10Net SymDag) (decs : List LS10Decision)
    (htrace :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs))
    (hh0 :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      netMaxHeight (ls10CompileNet ops t withNfrc) ≤ 22 * n) :
    let A := max (max B (T.effDelta delta)) (max C 2)
    let R := 2 * T.c_comp
    let L := log2Nat (n + u + 1) + 1
    let LL := log2Nat L + 1
    let logR_eval := log2Nat (maxR + 1) + 2
    ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
    -- (I) Constant `st_FF ≤ K` ⇒ UNCONDITIONAL `DetPolyRAM(n + u)`
    (∀ K : Nat, netMaxDDStrahlerTwoTier T delta C netU ≤ K →
      let polySz := A * (22 * (n + u) + 1) ^ (K + 1) * R ^ K + T.c_tier1
      let polyCost := 4 * polySz * logR_eval + 1
      ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
        let G := (realize d.toPA).val.compile
        G.toPA = d.toPA ∧ (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
        G.size ≤ polySz ∧ G.totalEvalSteps ≤ polyCost) ∧
    -- (II) `st_FF ≤ c · log₂(log₂(n + u + 1) + 1) + K` ⇒ UNCONDITIONAL `DetSubQuasiPolyRAM` (`2^{O(log N · log log N)}`)
    (∀ c K : Nat, netMaxDDStrahlerTwoTier T delta C netU ≤ c * log2Nat (log2Nat (n + u + 1) + 1) + K →
      let Q := (c + K + 1) * (log2Nat R + 9)
      let subqpSz := A * 2 ^ (Q * LL * L) + T.c_tier1
      let subqpCost := 4 * subqpSz * logR_eval + 1
      ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
        let G := (realize d.toPA).val.compile
        G.toPA = d.toPA ∧ (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
        G.size ≤ subqpSz ∧ G.totalEvalSteps ≤ subqpCost) ∧
    -- (III) `st_FF ≤ c · log₂(n + u + 1) + K` ⇒ UNCONDITIONAL `DetQuasiPolyRAM` (`2^{O(log² N)}`)
    (∀ c K : Nat, netMaxDDStrahlerTwoTier T delta C netU ≤ c * log2Nat (n + u + 1) + K →
      let Q := (c + K + 1) * (log2Nat R + 9)
      let qpSz := A * 2 ^ (Q * L * L) + T.c_tier1
      let qpCost := 4 * qpSz * logR_eval + 1
      ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
        let G := (realize d.toPA).val.compile
        G.toPA = d.toPA ∧ (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
        G.size ≤ qpSz ∧ G.totalEvalSteps ≤ qpCost) := by
  dsimp only at htrace hh0 ⊢
  let rSimple : ∀ f : PAHomeo, { G : SegSLP // G.toPA = f } := fun f =>
    ⟨(realize f).val.compile, by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩
  let ops := realizedSymWireOps rSimple
  let A := max (max B (T.effDelta delta)) (max C 2)
  let R := 2 * T.c_comp
  let logR_eval := log2Nat (maxR + 1) + 2
  have hbisim := theorem_ls10_wireHom_bisimulation ops paWireOps SymDag.toPA (realizedSymWireHom rSimple)
  have href : ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) := by
    rw [← hbisim.1 t withNfrc, ← hbisim.2.2 u (ls10CompileNet ops t withNfrc), htrace]; rfl
  have htr_inv := theorem_ls10_trace_height_and_atoms_bound (fun d x => evalSegSLP (rSimple d.toPA).val x)
  have hbase0 : netAllBaseAtoms (ls10CompileNet ops t withNfrc) := htr_inv.1 t withNfrc
  have hrun_inv := htr_inv.2.2 u (ls10CompileNet ops t withNfrc) netU decs hbase0 htrace
  have hH_le : netMaxHeight netU ≤ 22 * (n + u) := by
    have h1 := hrun_inv.1; dsimp only [ops, rSimple] at h1; rw [Nat.mul_add]; omega
  have hH_iff := (netMaxHeight_le_iff netU (22 * (n + u))).mp hH_le
  have hwireCore : ∀ (S : Nat), netMaxDDStrahlerTwoTier T delta C netU ≤ S →
      ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
        let G := (realize d.toPA).val.compile
        G.toPA = d.toPA ∧
        (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
        G.size ≤ A * ((22 * (n + u) + 1) ^ (S + 1) * R ^ S) + T.c_tier1 ∧
        G.maxReps ≤ maxR := by
    intro S hS d hd
    have hS_iff := (netMaxDDStrahlerTwoTier_le_iff T delta C netU S).mp hS
    have hprops : d.height ≤ 22 * (n + u) ∧ d.allBaseAtoms ∧ d.ddStrahlerTwoTier T delta C ≤ S := by
      rcases hd with ⟨nd, hnd, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨hH_iff.1 nd hnd, hrun_inv.2.1 nd hnd, hS_iff.1 nd hnd⟩
      · exact ⟨hH_iff.2 e he, hrun_inv.2.2 e he, hS_iff.2 e he⟩
    dsimp only
    let H := (realize d.toPA).val
    let G := H.compile
    have hHsnd := theorem_hierSegSLP_compile_sound H
    have hGpa : G.toPA = d.toPA := by rw [hHsnd.2.1, (realize d.toPA).property.1]
    have hGsz : G.size ≤ T.mu d.toPA := Nat.le_trans hHsnd.2.2.1 (realize d.toPA).property.2.1
    have hGmr : G.maxReps ≤ maxR := (realize d.toPA).property.2.2
    have hat : d.toQuotDeriv.allAtomsBoundedG T.coreMeasure B :=
      SymDag.allBaseAtoms_atomsBoundedG T.coreMeasure B hid hxg hxi d hprops.2.1
    have hbd := theorem_two_tier_ff_strahler_size_bound T delta C B d.toQuotDeriv hat
    have hR_pos : 1 ≤ R := by have := T.hc_pos; omega
    have hpow_h : (d.height + 1) ^ (d.ddStrahlerTwoTier T delta C + 1) ≤ (22 * (n + u) + 1) ^ (S + 1) :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow_r : R ^ (d.ddStrahlerTwoTier T delta C) ≤ R ^ S := Nat.pow_le_pow_right hR_pos hprops.2.2
    have hsz1 : G.size ≤ A * (22 * (n + u) + 1) ^ (S + 1) * R ^ S + T.c_tier1 :=
      Nat.le_trans hGsz (Nat.le_trans hbd
        (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left A hpow_h) hpow_r) T.c_tier1))
    rw [Nat.mul_assoc A] at hsz1
    exact ⟨hGpa, fun x => by rw [theorem_evalSegSLP_sound, hGpa], hsz1, hGmr⟩
  have hcostOf : ∀ (G : SegSLP) (szBd : Nat), G.size ≤ szBd → G.maxReps ≤ maxR →
      G.totalEvalSteps ≤ 4 * szBd * logR_eval + 1 := by
    intro G szBd hsz hmr
    have hev := theorem_evalSegSLP_polyram_cost G
    have hlog : log2Nat (G.maxReps + 1) + 2 ≤ logR_eval :=
      Nat.add_le_add_right (log2Nat_mono (Nat.add_le_add_right hmr 1)) 2
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsz) hlog
    omega
  refine ⟨href, ?_, ?_, ?_⟩
  · intro K hK d hd
    have hc := hwireCore K hK d hd
    have hsz : (realize d.toPA).val.compile.size ≤ A * (22 * (n + u) + 1) ^ (K + 1) * R ^ K + T.c_tier1 := by
      have := hc.2.2.1; rwa [← Nat.mul_assoc A] at this
    exact ⟨hc.1, hc.2.1, hsz, hcostOf _ _ hsz hc.2.2.2⟩
  · intro c K hll d hd
    let S := c * log2Nat (log2Nat (n + u + 1) + 1) + K
    have hc := hwireCore S hll d hd
    have ha := theorem_subquasipoly_loglog_arith_bound n u S R c K (Nat.le_refl S)
    have hsz : (realize d.toPA).val.compile.size ≤
        A * 2 ^ ((c + K + 1) * (log2Nat R + 9) * (log2Nat (log2Nat (n + u + 1) + 1) + 1) * (log2Nat (n + u + 1) + 1)) + T.c_tier1 :=
      Nat.le_trans hc.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left A ha) T.c_tier1)
    exact ⟨hc.1, hc.2.1, hsz, hcostOf _ _ hsz hc.2.2.2⟩
  · intro c K hlog d hd
    let S := c * log2Nat (n + u + 1) + K
    have hc := hwireCore S hlog d hd
    have ha := theorem_quasipoly_arith_bound n u S R c K (Nat.le_refl S)
    have hsz : (realize d.toPA).val.compile.size ≤
        A * 2 ^ ((c + K + 1) * (log2Nat R + 9) * (log2Nat (n + u + 1) + 1) * (log2Nat (n + u + 1) + 1)) + T.c_tier1 :=
      Nat.le_trans hc.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_left A ha) T.c_tier1)
    exact ⟨hc.1, hc.2.1, hsz, hcostOf _ _ hsz hc.2.2.2⟩

-- =============================================================================
-- 7B. DAG No-Shared-Amplification Strahler Bound (`st_FF ≤ log₂(|D_quot| + 1) + d_ov`)
--     & Constructive Sharpness Separation (100% Fuel-Structural, ZERO `Classical.choice`!)
-- =============================================================================

def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow p n + (if p n then 1 else 0)

theorem countBelow_le (p : Nat → Bool) (n : Nat) : countBelow p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih => unfold countBelow; cases p k <;> simp <;> omega

theorem countBelow_mono_bound (p : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    countBelow p a ≤ countBelow p b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    change countBelow p a ≤ countBelow p m + (if p m then 1 else 0)
    omega

theorem countBelow_mono (p q : Nat → Bool) (n : Nat)
    (h : ∀ j < n, p j = true → q j = true) : countBelow p n ≤ countBelow q n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hrec := ih (fun j hj hp => h j (by omega) hp)
    unfold countBelow
    cases hp : p k with
    | false => cases q k <;> simp <;> omega
    | true => have hq : q k = true := h k (Nat.lt_succ_self k) hp; simp [hq]; omega

theorem countBelow_disjoint_or (p q : Nat → Bool) (n : Nat)
    (hdisj : ∀ j < n, p j = true → q j = false) :
    countBelow (fun j => p j || q j) n = countBelow p n + countBelow q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hrec := ih (fun j hj hp => hdisj j (by omega) hp)
    unfold countBelow; rw [hrec]
    cases hp : p k with
    | false => cases q k <;> simp <;> omega
    | true => have hq : q k = false := hdisj k (Nat.lt_succ_self k) hp; simp [hq]; omega

inductive QuotDagNode where
  | base
  | unary     (c : Nat)
  | flatMerge (l r : Nat)
  | ffSubadd  (l r : Nat)
  deriving DecidableEq, Repr

def QuotDagNode.wf (i : Nat) : QuotDagNode → Prop
  | .base => True
  | .unary c => c < i
  | .flatMerge l r => l < i ∧ r < i
  | .ffSubadd l r => l < i ∧ r < i

def QuotDagWF (nodes : List QuotDagNode) : Prop :=
  ∀ i (hi : i < nodes.length), (nodes[i]'hi).wf i

/-- Pure structural-fuel Strahler evaluator on a semantic-quotient DAG (ZERO `WellFounded`, ZERO `Classical.choice`!). -/
def dagStrahlerFuel (nodes : List QuotDagNode) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match nodes[i]? with
    | some (.unary c) => if c < i then dagStrahlerFuel nodes fuel c else 0
    | some (.flatMerge l r) =>
      if l < i ∧ r < i then max (dagStrahlerFuel nodes fuel l) (dagStrahlerFuel nodes fuel r) else 0
    | some (.ffSubadd l r) =>
      if l < i ∧ r < i then
        let sl := dagStrahlerFuel nodes fuel l
        let sr := dagStrahlerFuel nodes fuel r
        if sl = sr then sl + 1 else max sl sr
      else 0
    | _ => 0

theorem dagStrahlerFuel_eq_of_gt (nodes : List QuotDagNode) :
    ∀ (f1 f2 i : Nat), i < f1 → i < f2 → dagStrahlerFuel nodes f1 i = dagStrahlerFuel nodes f2 i := by
  intro f1; induction f1 with
  | zero => intro _ i h1 _; omega
  | succ f1 ih =>
    intro f2 i h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold dagStrahlerFuel
      cases nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | base => rfl
        | unary c =>
          dsimp only; by_cases hc : c < i
          · simp only [hc, ↓reduceIte]; exact ih f2 c (by omega) (by omega)
          · simp [hc]
        | flatMerge l r =>
          dsimp only; by_cases hlr : l < i ∧ r < i
          · simp only [hlr, and_self, ↓reduceIte, ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
          · simp [hlr]
        | ffSubadd l r =>
          dsimp only; by_cases hlr : l < i ∧ r < i
          · simp only [hlr, and_self, ↓reduceIte, ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
          · simp [hlr]

def dagStrahler (nodes : List QuotDagNode) (i : Nat) : Nat :=
  dagStrahlerFuel nodes (i + 1) i

private theorem dagStrahlerFuel_succ (nodes : List QuotDagNode) (fuel i : Nat) :
    dagStrahlerFuel nodes (fuel + 1) i =
      match nodes[i]? with
      | some (.unary c) => if c < i then dagStrahlerFuel nodes fuel c else 0
      | some (.flatMerge l r) =>
        if l < i ∧ r < i then max (dagStrahlerFuel nodes fuel l) (dagStrahlerFuel nodes fuel r) else 0
      | some (.ffSubadd l r) =>
        if l < i ∧ r < i then
          let sl := dagStrahlerFuel nodes fuel l
          let sr := dagStrahlerFuel nodes fuel r
          if sl = sr then sl + 1 else max sl sr
        else 0
      | _ => 0 := rfl

theorem dagStrahler_base (nodes : List QuotDagNode) (i : Nat) (h : nodes[i]? = some .base) :
    dagStrahler nodes i = 0 := by unfold dagStrahler; rw [dagStrahlerFuel_succ, h]

theorem dagStrahler_unary (nodes : List QuotDagNode) (i c : Nat) (h : nodes[i]? = some (.unary c)) (hc : c < i) :
    dagStrahler nodes i = dagStrahler nodes c := by
  calc dagStrahler nodes i
    _ = dagStrahlerFuel nodes (i + 1) i := rfl
    _ = if c < i then dagStrahlerFuel nodes i c else 0 := by rw [dagStrahlerFuel_succ, h]
    _ = dagStrahlerFuel nodes i c := if_pos hc
    _ = dagStrahler nodes c := dagStrahlerFuel_eq_of_gt nodes i (c + 1) c hc (Nat.lt_succ_self c)

theorem dagStrahler_flatMerge (nodes : List QuotDagNode) (i l r : Nat)
    (h : nodes[i]? = some (.flatMerge l r)) (hl : l < i) (hr : r < i) :
    dagStrahler nodes i = max (dagStrahler nodes l) (dagStrahler nodes r) := by
  calc dagStrahler nodes i
    _ = dagStrahlerFuel nodes (i + 1) i := rfl
    _ = if l < i ∧ r < i then max (dagStrahlerFuel nodes i l) (dagStrahlerFuel nodes i r) else 0 := by
          rw [dagStrahlerFuel_succ, h]
    _ = max (dagStrahlerFuel nodes i l) (dagStrahlerFuel nodes i r) := if_pos ⟨hl, hr⟩
    _ = max (dagStrahler nodes l) (dagStrahler nodes r) := by
          rw [dagStrahlerFuel_eq_of_gt nodes i (l + 1) l hl (Nat.lt_succ_self l),
              dagStrahlerFuel_eq_of_gt nodes i (r + 1) r hr (Nat.lt_succ_self r)]; rfl

theorem dagStrahler_ffSubadd (nodes : List QuotDagNode) (i l r : Nat)
    (h : nodes[i]? = some (.ffSubadd l r)) (hl : l < i) (hr : r < i) :
    dagStrahler nodes i =
      if dagStrahler nodes l = dagStrahler nodes r then dagStrahler nodes l + 1
      else max (dagStrahler nodes l) (dagStrahler nodes r) := by
  calc dagStrahler nodes i
    _ = dagStrahlerFuel nodes (i + 1) i := rfl
    _ = if l < i ∧ r < i then
          if dagStrahlerFuel nodes i l = dagStrahlerFuel nodes i r then dagStrahlerFuel nodes i l + 1
          else max (dagStrahlerFuel nodes i l) (dagStrahlerFuel nodes i r)
        else 0 := by rw [dagStrahlerFuel_succ, h]
    _ = if dagStrahlerFuel nodes i l = dagStrahlerFuel nodes i r then dagStrahlerFuel nodes i l + 1
        else max (dagStrahlerFuel nodes i l) (dagStrahlerFuel nodes i r) := if_pos ⟨hl, hr⟩
    _ = if dagStrahler nodes l = dagStrahler nodes r then dagStrahler nodes l + 1
        else max (dagStrahler nodes l) (dagStrahler nodes r) := by
          rw [dagStrahlerFuel_eq_of_gt nodes i (l + 1) l hl (Nat.lt_succ_self l),
              dagStrahlerFuel_eq_of_gt nodes i (r + 1) r hr (Nat.lt_succ_self r)]; rfl

/-- Pure structural-fuel reachable `[F, F]`-amplification node membership `ampReach(i)`. -/
def dagAmpMemFuel (nodes : List QuotDagNode) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, i, j =>
    let selfHit := (j == i) && decide (1 ≤ dagStrahler nodes i)
    match nodes[i]? with
    | some (.unary c) => if c < i then selfHit || dagAmpMemFuel nodes fuel c j else selfHit
    | some (.flatMerge l r) =>
      if l < i ∧ r < i then selfHit || dagAmpMemFuel nodes fuel l j || dagAmpMemFuel nodes fuel r j else selfHit
    | some (.ffSubadd l r) =>
      if l < i ∧ r < i then selfHit || dagAmpMemFuel nodes fuel l j || dagAmpMemFuel nodes fuel r j else selfHit
    | _ => selfHit

theorem dagAmpMemFuel_eq_of_gt (nodes : List QuotDagNode) :
    ∀ (f1 f2 i j : Nat), i < f1 → i < f2 → dagAmpMemFuel nodes f1 i j = dagAmpMemFuel nodes f2 i j := by
  intro f1; induction f1 with
  | zero => intro _ i _ h1 _; omega
  | succ f1 ih =>
    intro f2 i j h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold dagAmpMemFuel
      cases nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | base => rfl
        | unary c =>
          dsimp only; by_cases hc : c < i
          · simp only [hc, ↓reduceIte, ih f2 c j (by omega) (by omega)]
          · simp [hc]
        | flatMerge l r =>
          dsimp only; by_cases hlr : l < i ∧ r < i
          · simp only [hlr, and_self, ↓reduceIte, ih f2 l j (by omega) (by omega), ih f2 r j (by omega) (by omega)]
          · simp [hlr]
        | ffSubadd l r =>
          dsimp only; by_cases hlr : l < i ∧ r < i
          · simp only [hlr, and_self, ↓reduceIte, ih f2 l j (by omega) (by omega), ih f2 r j (by omega) (by omega)]
          · simp [hlr]

def dagAmpMem (nodes : List QuotDagNode) (i j : Nat) : Bool :=
  dagAmpMemFuel nodes (i + 1) i j

private theorem dagAmpMemFuel_succ (nodes : List QuotDagNode) (fuel i j : Nat) :
    dagAmpMemFuel nodes (fuel + 1) i j =
      let selfHit := (j == i) && decide (1 ≤ dagStrahler nodes i)
      match nodes[i]? with
      | some (.unary c) => if c < i then selfHit || dagAmpMemFuel nodes fuel c j else selfHit
      | some (.flatMerge l r) =>
        if l < i ∧ r < i then selfHit || dagAmpMemFuel nodes fuel l j || dagAmpMemFuel nodes fuel r j else selfHit
      | some (.ffSubadd l r) =>
        if l < i ∧ r < i then selfHit || dagAmpMemFuel nodes fuel l j || dagAmpMemFuel nodes fuel r j else selfHit
      | _ => selfHit := rfl

theorem dagAmpMem_self (nodes : List QuotDagNode) (i : Nat) (hpos : 1 ≤ dagStrahler nodes i) :
    dagAmpMem nodes i i = true := by
  unfold dagAmpMem; rw [dagAmpMemFuel_succ]
  have hs : ((i == i) && decide (1 ≤ dagStrahler nodes i)) = true := by
    have hii : (i == i) = true := decide_eq_true (rfl : i = i)
    rw [hii, decide_eq_true hpos]; rfl
  cases nodes[i]? with
  | none => exact hs
  | some nd =>
    cases nd with
    | base => exact hs
    | unary c =>
      dsimp only; by_cases h : c < i
      · rw [if_pos h, hs, Bool.true_or]
      · rw [if_neg h]; exact hs
    | flatMerge l r =>
      dsimp only; by_cases h : l < i ∧ r < i
      · rw [if_pos h, hs, Bool.true_or, Bool.true_or]
      · rw [if_neg h]; exact hs
    | ffSubadd l r =>
      dsimp only; by_cases h : l < i ∧ r < i
      · rw [if_pos h, hs, Bool.true_or, Bool.true_or]
      · rw [if_neg h]; exact hs

theorem dagAmpMem_unary (nodes : List QuotDagNode) (i c j : Nat)
    (h : nodes[i]? = some (.unary c)) (hc : c < i) :
    dagAmpMem nodes i j = (((j == i) && decide (1 ≤ dagStrahler nodes i)) || dagAmpMem nodes c j) := by
  let s := (j == i) && decide (1 ≤ dagStrahler nodes i)
  calc dagAmpMem nodes i j
    _ = dagAmpMemFuel nodes (i + 1) i j := rfl
    _ = if c < i then s || dagAmpMemFuel nodes i c j else s := by rw [dagAmpMemFuel_succ, h]
    _ = (s || dagAmpMemFuel nodes i c j) := if_pos hc
    _ = (s || dagAmpMem nodes c j) := by
          rw [dagAmpMemFuel_eq_of_gt nodes i (c + 1) c j hc (Nat.lt_succ_self c)]; rfl

theorem dagAmpMem_flatMerge (nodes : List QuotDagNode) (i l r j : Nat)
    (h : nodes[i]? = some (.flatMerge l r)) (hl : l < i) (hr : r < i) :
    dagAmpMem nodes i j =
      (((j == i) && decide (1 ≤ dagStrahler nodes i)) || dagAmpMem nodes l j || dagAmpMem nodes r j) := by
  let s := (j == i) && decide (1 ≤ dagStrahler nodes i)
  calc dagAmpMem nodes i j
    _ = dagAmpMemFuel nodes (i + 1) i j := rfl
    _ = if l < i ∧ r < i then s || dagAmpMemFuel nodes i l j || dagAmpMemFuel nodes i r j else s := by
          rw [dagAmpMemFuel_succ, h]
    _ = (s || dagAmpMemFuel nodes i l j || dagAmpMemFuel nodes i r j) := if_pos ⟨hl, hr⟩
    _ = (s || dagAmpMem nodes l j || dagAmpMem nodes r j) := by
          rw [dagAmpMemFuel_eq_of_gt nodes i (l + 1) l j hl (Nat.lt_succ_self l),
              dagAmpMemFuel_eq_of_gt nodes i (r + 1) r j hr (Nat.lt_succ_self r)]; rfl

theorem dagAmpMem_ffSubadd (nodes : List QuotDagNode) (i l r j : Nat)
    (h : nodes[i]? = some (.ffSubadd l r)) (hl : l < i) (hr : r < i) :
    dagAmpMem nodes i j =
      (((j == i) && decide (1 ≤ dagStrahler nodes i)) || dagAmpMem nodes l j || dagAmpMem nodes r j) := by
  let s := (j == i) && decide (1 ≤ dagStrahler nodes i)
  calc dagAmpMem nodes i j
    _ = dagAmpMemFuel nodes (i + 1) i j := rfl
    _ = if l < i ∧ r < i then s || dagAmpMemFuel nodes i l j || dagAmpMemFuel nodes i r j else s := by
          rw [dagAmpMemFuel_succ, h]
    _ = (s || dagAmpMemFuel nodes i l j || dagAmpMemFuel nodes i r j) := if_pos ⟨hl, hr⟩
    _ = (s || dagAmpMem nodes l j || dagAmpMem nodes r j) := by
          rw [dagAmpMemFuel_eq_of_gt nodes i (l + 1) l j hl (Nat.lt_succ_self l),
              dagAmpMemFuel_eq_of_gt nodes i (r + 1) r j hr (Nat.lt_succ_self r)]; rfl

theorem dagAmpMem_le (nodes : List QuotDagNode) :
    ∀ (f i j : Nat), dagAmpMemFuel nodes f i j = true → j ≤ i := by
  intro f; induction f with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro i j hmem
    unfold dagAmpMemFuel at hmem
    cases hget : nodes[i]? with
    | none => rw [hget] at hmem; simp only [Bool.and_eq_true, beq_iff_eq] at hmem; omega
    | some nd =>
      rw [hget] at hmem
      cases nd with
      | base => simp only [Bool.and_eq_true, beq_iff_eq] at hmem; omega
      | unary c =>
        dsimp only at hmem; split at hmem
        · rename_i hlt; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
          rcases hmem with ⟨rfl, _⟩ | hc
          · exact Nat.le_refl _
          · have := ih c j hc; omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmem; omega
      | flatMerge l r =>
        dsimp only at hmem; split at hmem
        · rename_i hlt; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
          rcases hmem with (⟨rfl, _⟩ | hl) | hr
          · exact Nat.le_refl _
          · have := ih l j hl; omega
          · have := ih r j hr; omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmem; omega
      | ffSubadd l r =>
        dsimp only at hmem; split at hmem
        · rename_i hlt; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
          rcases hmem with (⟨rfl, _⟩ | hl) | hr
          · exact Nat.le_refl _
          · have := ih l j hl; omega
          · have := ih r j hr; omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmem; omega

def dagHasSharedAmp (nodes : List QuotDagNode) (l r : Nat) : Bool :=
  (List.range (max l r + 1)).any (fun j => dagAmpMem nodes l j && dagAmpMem nodes r j)

theorem dagHasSharedAmp_false_implies_disjoint (nodes : List QuotDagNode) (l r : Nat)
    (h : dagHasSharedAmp nodes l r = false) :
    ∀ j : Nat, dagAmpMem nodes l j = true → dagAmpMem nodes r j = false := by
  intro j hlj
  have hj_le : j ≤ max l r := Nat.le_trans (dagAmpMem_le nodes (l + 1) l j hlj) (Nat.le_max_left l r)
  have hj_mem : j ∈ List.range (max l r + 1) := List.mem_range.mpr (by omega)
  unfold dagHasSharedAmp at h
  cases hrj : dagAmpMem nodes r j with
  | false => rfl
  | true =>
    have hany : (List.range (max l r + 1)).any (fun k => dagAmpMem nodes l k && dagAmpMem nodes r k) = true :=
      List.any_eq_true.mpr ⟨j, hj_mem, by simp [hlj, hrj]⟩
    rw [hany] at h; cases h

/-- Pure structural-fuel shared-amplification overlap depth `dagOverlap`. -/
def dagOverlapFuel (nodes : List QuotDagNode) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match nodes[i]? with
    | some (.unary c) => if c < i then dagOverlapFuel nodes fuel c else 0
    | some (.flatMerge l r) =>
      if l < i ∧ r < i then max (dagOverlapFuel nodes fuel l) (dagOverlapFuel nodes fuel r) else 0
    | some (.ffSubadd l r) =>
      if l < i ∧ r < i then
        let ov := max (dagOverlapFuel nodes fuel l) (dagOverlapFuel nodes fuel r)
        if decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r then ov + 1 else ov
      else 0
    | _ => 0

theorem dagOverlapFuel_eq_of_gt (nodes : List QuotDagNode) :
    ∀ (f1 f2 i : Nat), i < f1 → i < f2 → dagOverlapFuel nodes f1 i = dagOverlapFuel nodes f2 i := by
  intro f1; induction f1 with
  | zero => intro _ i h1 _; omega
  | succ f1 ih =>
    intro f2 i h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold dagOverlapFuel
      cases nodes[i]? with
      | none => rfl
      | some nd =>
        cases nd with
        | base => rfl
        | unary c =>
          dsimp only; by_cases hc : c < i
          · simp only [hc, ↓reduceIte]; exact ih f2 c (by omega) (by omega)
          · simp [hc]
        | flatMerge l r =>
          dsimp only; by_cases hlr : l < i ∧ r < i
          · simp only [hlr, and_self, ↓reduceIte, ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
          · simp [hlr]
        | ffSubadd l r =>
          dsimp only; by_cases hlr : l < i ∧ r < i
          · simp only [hlr, and_self, ↓reduceIte, ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
          · simp [hlr]

def dagOverlap (nodes : List QuotDagNode) (i : Nat) : Nat :=
  dagOverlapFuel nodes (i + 1) i

private theorem dagOverlapFuel_succ (nodes : List QuotDagNode) (fuel i : Nat) :
    dagOverlapFuel nodes (fuel + 1) i =
      match nodes[i]? with
      | some (.unary c) => if c < i then dagOverlapFuel nodes fuel c else 0
      | some (.flatMerge l r) =>
        if l < i ∧ r < i then max (dagOverlapFuel nodes fuel l) (dagOverlapFuel nodes fuel r) else 0
      | some (.ffSubadd l r) =>
        if l < i ∧ r < i then
          let ov := max (dagOverlapFuel nodes fuel l) (dagOverlapFuel nodes fuel r)
          if decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r then ov + 1 else ov
        else 0
      | _ => 0 := rfl

theorem dagOverlap_base (nodes : List QuotDagNode) (i : Nat) (h : nodes[i]? = some .base) :
    dagOverlap nodes i = 0 := by unfold dagOverlap; rw [dagOverlapFuel_succ, h]

theorem dagOverlap_unary (nodes : List QuotDagNode) (i c : Nat) (h : nodes[i]? = some (.unary c)) (hc : c < i) :
    dagOverlap nodes i = dagOverlap nodes c := by
  calc dagOverlap nodes i
    _ = dagOverlapFuel nodes (i + 1) i := rfl
    _ = if c < i then dagOverlapFuel nodes i c else 0 := by rw [dagOverlapFuel_succ, h]
    _ = dagOverlapFuel nodes i c := if_pos hc
    _ = dagOverlap nodes c := dagOverlapFuel_eq_of_gt nodes i (c + 1) c hc (Nat.lt_succ_self c)

theorem dagOverlap_flatMerge (nodes : List QuotDagNode) (i l r : Nat)
    (h : nodes[i]? = some (.flatMerge l r)) (hl : l < i) (hr : r < i) :
    dagOverlap nodes i = max (dagOverlap nodes l) (dagOverlap nodes r) := by
  calc dagOverlap nodes i
    _ = dagOverlapFuel nodes (i + 1) i := rfl
    _ = if l < i ∧ r < i then max (dagOverlapFuel nodes i l) (dagOverlapFuel nodes i r) else 0 := by
          rw [dagOverlapFuel_succ, h]
    _ = max (dagOverlapFuel nodes i l) (dagOverlapFuel nodes i r) := if_pos ⟨hl, hr⟩
    _ = max (dagOverlap nodes l) (dagOverlap nodes r) := by
          rw [dagOverlapFuel_eq_of_gt nodes i (l + 1) l hl (Nat.lt_succ_self l),
              dagOverlapFuel_eq_of_gt nodes i (r + 1) r hr (Nat.lt_succ_self r)]; rfl

theorem dagOverlap_ffSubadd (nodes : List QuotDagNode) (i l r : Nat)
    (h : nodes[i]? = some (.ffSubadd l r)) (hl : l < i) (hr : r < i) :
    dagOverlap nodes i =
      if decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r then
        max (dagOverlap nodes l) (dagOverlap nodes r) + 1
      else max (dagOverlap nodes l) (dagOverlap nodes r) := by
  let b := decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r
  calc dagOverlap nodes i
    _ = dagOverlapFuel nodes (i + 1) i := rfl
    _ = if l < i ∧ r < i then
          if b then max (dagOverlapFuel nodes i l) (dagOverlapFuel nodes i r) + 1
          else max (dagOverlapFuel nodes i l) (dagOverlapFuel nodes i r)
        else 0 := by rw [dagOverlapFuel_succ, h]
    _ = if b then max (dagOverlapFuel nodes i l) (dagOverlapFuel nodes i r) + 1
        else max (dagOverlapFuel nodes i l) (dagOverlapFuel nodes i r) := if_pos ⟨hl, hr⟩
    _ = if b then max (dagOverlap nodes l) (dagOverlap nodes r) + 1
        else max (dagOverlap nodes l) (dagOverlap nodes r) := by
          rw [dagOverlapFuel_eq_of_gt nodes i (l + 1) l hl (Nat.lt_succ_self l),
              dagOverlapFuel_eq_of_gt nodes i (r + 1) r hr (Nat.lt_succ_self r)]; rfl

def dagAmpCount (nodes : List QuotDagNode) (i : Nat) : Nat :=
  countBelow (dagAmpMem nodes i) (i + 1)

theorem dagAmpCount_le_len (nodes : List QuotDagNode) (i : Nat) (hi : i < nodes.length) :
    dagAmpCount nodes i ≤ nodes.length :=
  Nat.le_trans (countBelow_le _ (i + 1)) (by omega)

/-- **Core Exponential-Growth Invariant (ZERO `Classical.choice`, ZERO `+1` slack!)**:
    `2 ^ (dagStrahler nodes i - dagOverlap nodes i) ≤ dagAmpCount nodes i + 1`! -/
theorem theorem_dag_ampCount_ge_pow2_sub_one (nodes : List QuotDagNode) (hwf : QuotDagWF nodes) :
    ∀ i < nodes.length,
      2 ^ (dagStrahler nodes i - dagOverlap nodes i) ≤ dagAmpCount nodes i + 1 := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget : nodes[i]? = some (nodes[i]'hi) := List.getElem?_eq_getElem hi
    have hnd_wf := hwf i hi
    have hcount_child : ∀ c : Nat, c < i → (∀ j, dagAmpMem nodes c j = true → dagAmpMem nodes i j = true) →
        dagAmpCount nodes c ≤ dagAmpCount nodes i := by
      intro c hci hsub
      unfold dagAmpCount
      have h1 : countBelow (dagAmpMem nodes c) (c + 1) ≤ countBelow (dagAmpMem nodes i) (c + 1) :=
        countBelow_mono _ _ (c + 1) (fun j _ hj => hsub j hj)
      exact Nat.le_trans h1 (countBelow_mono_bound (dagAmpMem nodes i) (by omega))
    cases hnd : nodes[i]'hi with
    | base =>
      rw [hnd] at hget
      rw [dagStrahler_base nodes i hget]; simp
    | unary c =>
      rw [hnd] at hnd_wf hget; dsimp only [QuotDagNode.wf] at hnd_wf
      have hsub : ∀ j, dagAmpMem nodes c j = true → dagAmpMem nodes i j = true := by
        intro j hj; rw [dagAmpMem_unary nodes i c j hget hnd_wf, hj, Bool.or_true]
      rw [dagStrahler_unary nodes i c hget hnd_wf, dagOverlap_unary nodes i c hget hnd_wf]
      exact Nat.le_trans (ih c hnd_wf (by omega)) (Nat.add_le_add_right (hcount_child c hnd_wf hsub) 1)
    | flatMerge l r =>
      rw [hnd] at hnd_wf hget; dsimp only [QuotDagNode.wf] at hnd_wf
      have hsubL : ∀ j, dagAmpMem nodes l j = true → dagAmpMem nodes i j = true := by
        intro j hj; rw [dagAmpMem_flatMerge nodes i l r j hget hnd_wf.1 hnd_wf.2, hj, Bool.or_true, Bool.true_or]
      have hsubR : ∀ j, dagAmpMem nodes r j = true → dagAmpMem nodes i j = true := by
        intro j hj; rw [dagAmpMem_flatMerge nodes i l r j hget hnd_wf.1 hnd_wf.2, hj, Bool.or_true]
      rw [dagStrahler_flatMerge nodes i l r hget hnd_wf.1 hnd_wf.2,
          dagOverlap_flatMerge nodes i l r hget hnd_wf.1 hnd_wf.2]
      by_cases hlr : dagStrahler nodes l ≤ dagStrahler nodes r
      · rw [Nat.max_eq_right hlr]
        have hdiff : dagStrahler nodes r - max (dagOverlap nodes l) (dagOverlap nodes r) ≤
            dagStrahler nodes r - dagOverlap nodes r := Nat.sub_le_sub_left (Nat.le_max_right _ _) _
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff)
          (Nat.le_trans (ih r hnd_wf.2 (by omega)) (Nat.add_le_add_right (hcount_child r hnd_wf.2 hsubR) 1))
      · rw [Nat.max_eq_left (by omega)]
        have hdiff : dagStrahler nodes l - max (dagOverlap nodes l) (dagOverlap nodes r) ≤
            dagStrahler nodes l - dagOverlap nodes l := Nat.sub_le_sub_left (Nat.le_max_left _ _) _
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff)
          (Nat.le_trans (ih l hnd_wf.1 (by omega)) (Nat.add_le_add_right (hcount_child l hnd_wf.1 hsubL) 1))
    | ffSubadd l r =>
      rw [hnd] at hnd_wf hget; dsimp only [QuotDagNode.wf] at hnd_wf
      have hst := dagStrahler_ffSubadd nodes i l r hget hnd_wf.1 hnd_wf.2
      have hov := dagOverlap_ffSubadd nodes i l r hget hnd_wf.1 hnd_wf.2
      have hsubL : ∀ j, dagAmpMem nodes l j = true → dagAmpMem nodes i j = true := by
        intro j hj; rw [dagAmpMem_ffSubadd nodes i l r j hget hnd_wf.1 hnd_wf.2, hj, Bool.or_true, Bool.true_or]
      have hsubR : ∀ j, dagAmpMem nodes r j = true → dagAmpMem nodes i j = true := by
        intro j hj; rw [dagAmpMem_ffSubadd nodes i l r j hget hnd_wf.1 hnd_wf.2, hj, Bool.or_true]
      by_cases heq : dagStrahler nodes l = dagStrahler nodes r
      · rw [if_pos heq] at hst
        have hpos_i : 1 ≤ dagStrahler nodes i := by omega
        by_cases hsh : dagHasSharedAmp nodes l r = true
        · have hcond : (decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r) = true := by
            simp [heq, hsh]
          rw [if_pos hcond] at hov
          have hdiff : dagStrahler nodes i - dagOverlap nodes i ≤ dagStrahler nodes l - dagOverlap nodes l := by
            rw [hst, hov]; omega
          exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff)
            (Nat.le_trans (ih l hnd_wf.1 (by omega)) (Nat.add_le_add_right (hcount_child l hnd_wf.1 hsubL) 1))
        · have hshf : dagHasSharedAmp nodes l r = false := Bool.eq_false_iff.mpr hsh
          have hcond : (decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r) = false := by
            simp [hshf]
          rw [if_neg (by simp [hcond])] at hov
          have hdisj := dagHasSharedAmp_false_implies_disjoint nodes l r hshf
          have hself_i : dagAmpMem nodes i i = true := dagAmpMem_self nodes i hpos_i
          have hcount_i : dagAmpCount nodes l + dagAmpCount nodes r + 1 ≤ dagAmpCount nodes i := by
            unfold dagAmpCount
            change countBelow (dagAmpMem nodes l) (l + 1) + countBelow (dagAmpMem nodes r) (r + 1) + 1 ≤
              countBelow (dagAmpMem nodes i) i + (if dagAmpMem nodes i i then 1 else 0)
            rw [hself_i]; simp only [↓reduceIte]
            have hmono_or : countBelow (fun j => dagAmpMem nodes l j || dagAmpMem nodes r j) i ≤
                countBelow (dagAmpMem nodes i) i :=
              countBelow_mono _ _ i (fun j _ hj => by
                simp only [Bool.or_eq_true] at hj
                rcases hj with hl | hr
                · exact hsubL j hl
                · exact hsubR j hr)
            have hdisj_or : countBelow (fun j => dagAmpMem nodes l j || dagAmpMem nodes r j) i =
                countBelow (dagAmpMem nodes l) i + countBelow (dagAmpMem nodes r) i :=
              countBelow_disjoint_or _ _ i (fun j _ hl => hdisj j hl)
            have hpl := countBelow_mono_bound (dagAmpMem nodes l) (by omega : l + 1 ≤ i)
            have hpr := countBelow_mono_bound (dagAmpMem nodes r) (by omega : r + 1 ≤ i)
            omega
          let ovm := max (dagOverlap nodes l) (dagOverlap nodes r)
          rw [hov]
          by_cases hlt : dagStrahler nodes l < ovm
          · have hz : dagStrahler nodes i - ovm = 0 := by rw [hst]; omega
            rw [hz]; simp
          · have hrecL : 2 ^ (dagStrahler nodes l - ovm) ≤ dagAmpCount nodes l + 1 :=
              Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (Nat.le_max_left _ _) _))
                (ih l hnd_wf.1 (by omega))
            have hrecR : 2 ^ (dagStrahler nodes l - ovm) ≤ dagAmpCount nodes r + 1 := by
              rw [heq]
              exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (Nat.le_max_right _ _) _))
                (ih r hnd_wf.2 (by omega))
            have hsub_eq : dagStrahler nodes i - ovm = (dagStrahler nodes l - ovm) + 1 := by
              rw [hst]; omega
            rw [hsub_eq, Nat.pow_succ]; omega
      · rw [if_neg heq] at hst
        have hcond : (decide (dagStrahler nodes l = dagStrahler nodes r) && dagHasSharedAmp nodes l r) = false := by
          simp [heq]
        rw [if_neg (by simp [hcond])] at hov
        rw [hst, hov]
        by_cases hlr : dagStrahler nodes l ≤ dagStrahler nodes r
        · rw [Nat.max_eq_right hlr]
          have hdiff : dagStrahler nodes r - max (dagOverlap nodes l) (dagOverlap nodes r) ≤
              dagStrahler nodes r - dagOverlap nodes r := Nat.sub_le_sub_left (Nat.le_max_right _ _) _
          exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff)
            (Nat.le_trans (ih r hnd_wf.2 (by omega)) (Nat.add_le_add_right (hcount_child r hnd_wf.2 hsubR) 1))
        · rw [Nat.max_eq_left (by omega)]
          have hdiff : dagStrahler nodes l - max (dagOverlap nodes l) (dagOverlap nodes r) ≤
              dagStrahler nodes l - dagOverlap nodes l := Nat.sub_le_sub_left (Nat.le_max_left _ _) _
          exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiff)
            (Nat.le_trans (ih l hnd_wf.1 (by omega)) (Nat.add_le_add_right (hcount_child l hnd_wf.1 hsubL) 1))

/-- **HEADLINE THEOREM #2 (`theorem_no_shared_ff_amp_implies_strahler_le_logN`)**:
    Zero-`Classical.choice` DAG No-Shared-Amplification Strahler Bound `st ≤ log₂(|D_quot| + 1) + d_ov`. -/
theorem theorem_no_shared_ff_amp_implies_strahler_le_logN :
    (∀ (nodes : List QuotDagNode), QuotDagWF nodes → ∀ i < nodes.length,
      dagStrahler nodes i ≤ log2Nat (nodes.length + 1) + dagOverlap nodes i) ∧
    (∀ (nodes : List QuotDagNode), QuotDagWF nodes → ∀ i < nodes.length,
      dagOverlap nodes i = 0 → dagStrahler nodes i ≤ log2Nat (nodes.length + 1)) ∧
    (∀ (nodes : List QuotDagNode) (C_dag d_dag c_ov K_ov n u : Nat),
      QuotDagWF nodes →
      nodes.length ≤ C_dag * (n + u + 1) ^ d_dag →
      (∀ i < nodes.length, dagOverlap nodes i ≤ c_ov * log2Nat (n + u + 1) + K_ov) →
      ∀ i < nodes.length,
        dagStrahler nodes i ≤
          (d_dag + c_ov) * log2Nat (n + u + 1) + (log2Nat (C_dag + 1) + d_dag + K_ov + 3)) := by
  have hmain : ∀ (nodes : List QuotDagNode), QuotDagWF nodes → ∀ i < nodes.length,
      dagStrahler nodes i ≤ log2Nat (nodes.length + 1) + dagOverlap nodes i := by
    intro nodes hwf i hi
    have h1 := theorem_dag_ampCount_ge_pow2_sub_one nodes hwf i hi
    have h2 := dagAmpCount_le_len nodes i hi
    have h3 : 2 ^ (dagStrahler nodes i - dagOverlap nodes i) ≤ nodes.length + 1 := by omega
    have h4 := log2Nat_le_of_pow2_le h3
    omega
  refine ⟨hmain, fun nodes hwf i hi hov => by have := hmain nodes hwf i hi; omega, ?_⟩
  intro nodes C_dag d_dag c_ov K_ov n u hwf hlen hov i hi
  have h1 := hmain nodes hwf i hi
  have h2 := hov i hi
  have h3 : log2Nat (nodes.length + 1) ≤ log2Nat (C_dag * (n + u + 1) ^ d_dag + 1) :=
    log2Nat_mono (Nat.add_le_add_right hlen 1)
  have h4 := log2Nat_mul_add_le C_dag ((n + u + 1) ^ d_dag)
  have hx : n + u + 1 ≤ 2 ^ (log2Nat (n + u + 1) + 1) :=
    Nat.le_of_lt (pow2_log2Nat_succ_gt (n + u + 1))
  have hp : (n + u + 1) ^ d_dag ≤ 2 ^ (d_dag * (log2Nat (n + u + 1) + 1)) := by
    have hpow := Nat.pow_le_pow_left hx d_dag
    rwa [← Nat.pow_mul, Nat.mul_comm (log2Nat (n + u + 1) + 1) d_dag] at hpow
  have hlogp : log2Nat ((n + u + 1) ^ d_dag + 1) ≤ d_dag * (log2Nat (n + u + 1) + 1) + 1 :=
    Nat.le_trans (log2Nat_mono (Nat.add_le_add_right hp 1)) (log2Nat_pow2_succ_le _)
  have hdist : d_dag * (log2Nat (n + u + 1) + 1) = d_dag * log2Nat (n + u + 1) + d_dag := by
    rw [Nat.mul_add, Nat.mul_one]
  have hadd : (d_dag + c_ov) * log2Nat (n + u + 1) =
      d_dag * log2Nat (n + u + 1) + c_ov * log2Nat (n + u + 1) := Nat.add_mul _ _ _
  omega

theorem theorem_operational_ls10_no_shared_amp_detQuasiPolyRAM
    (T : TwoTierFFMeasure) (delta C B n u maxR C_dag d_dag c_ov K_ov : Nat)
    (hid : T.muFF PAHomeo.id ≤ B) (hxg : T.muFF PAHomeo.xGen ≤ B) (hxi : T.muFF PAHomeo.xInv ≤ B)
    (realize : ∀ f : PAHomeo, { H : HierSegSLP // H.toPA = f ∧ H.nodeBound ≤ T.mu f ∧ H.compile.maxReps ≤ maxR })
    (t : UTTerm) (withNfrc : Bool)
    (netU : LS10Net SymDag) (decs : List LS10Decision)
    (htrace :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs))
    (hh0 :
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      netMaxHeight (ls10CompileNet ops t withNfrc) ≤ 22 * n)
    (dag : List QuotDagNode) (hwf : QuotDagWF dag)
    (hdag_sz : dag.length ≤ C_dag * (n + u + 1) ^ d_dag)
    (hdag_ov : ∀ i < dag.length, dagOverlap dag i ≤ c_ov * log2Nat (n + u + 1) + K_ov)
    (hdom : ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      ∃ i < dag.length, d.ddStrahlerTwoTier T delta C ≤ dagStrahler dag i) :
    let A := max (max B (T.effDelta delta)) (max C 2)
    let R := 2 * T.c_comp
    let L := log2Nat (n + u + 1) + 1
    let cTot := d_dag + c_ov
    let KTot := log2Nat (C_dag + 1) + d_dag + K_ov + 3
    let Q := (cTot + KTot + 1) * (log2Nat R + 9)
    let qpSz := A * 2 ^ (Q * L * L) + T.c_tier1
    let qpCost := 4 * qpSz * (log2Nat (maxR + 1) + 2) + 1
    ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
    (∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
      let G := (realize d.toPA).val.compile
      G.toPA = d.toPA ∧ (∀ x : DyadPos, evalSegSLP G x = d.toPA.evalPt x) ∧
      G.size ≤ qpSz ∧ G.totalEvalSteps ≤ qpCost) := by
  have hcap := theorem_two_tier_ff_strahler_poly_and_quasipoly T delta C B n u maxR hid hxg hxi
    realize t withNfrc netU decs htrace hh0
  let cTot := d_dag + c_ov
  let KTot := log2Nat (C_dag + 1) + d_dag + K_ov + 3
  have hst_net : netMaxDDStrahlerTwoTier T delta C netU ≤ cTot * log2Nat (n + u + 1) + KTot := by
    rw [netMaxDDStrahlerTwoTier_le_iff]
    have hdag_bd := theorem_no_shared_ff_amp_implies_strahler_le_logN.2.2 dag C_dag d_dag c_ov K_ov n u hwf hdag_sz hdag_ov
    constructor
    · intro nd hnd
      rcases hdom nd.wire (Or.inl ⟨nd, hnd, rfl⟩) with ⟨i, hi, hle⟩
      exact Nat.le_trans hle (hdag_bd i hi)
    · intro e he
      rcases hdom e.2.2 (Or.inr ⟨e, he, rfl⟩) with ⟨i, hi, hle⟩
      exact Nat.le_trans hle (hdag_bd i hi)
  exact ⟨hcap.1, hcap.2.2.2 cTot KTot hst_net⟩

def sharedAmpDag : Nat → List QuotDagNode
  | 0 => [.base, .base, .ffSubadd 0 1]
  | k + 1 =>
    let prev := sharedAmpDag k
    let top := 2 * k + 2
    prev ++ [.unary top, .ffSubadd top (top + 1)]

theorem sharedAmpDag_len (k : Nat) : (sharedAmpDag k).length = 2 * k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sharedAmpDag; simp only [List.length_append, List.length_cons, List.length_nil, ih]; omega

theorem sharedAmpDag_wf (k : Nat) : QuotDagWF (sharedAmpDag k) := by
  induction k with
  | zero =>
    intro i hi
    match i, hi with
    | 0, _ => trivial
    | 1, _ => trivial
    | 2, _ => exact ⟨by omega, by omega⟩
    | _ + 3, hi => exact False.elim (by simp [sharedAmpDag] at hi; omega)
  | succ k ih =>
    intro i hi
    have hlen := sharedAmpDag_len k
    have hlen1 := sharedAmpDag_len (k + 1)
    by_cases hlt : i < (sharedAmpDag k).length
    · have hget : (sharedAmpDag (k + 1))[i]'hi = (sharedAmpDag k)[i]'hlt := by
        change (sharedAmpDag k ++ [.unary (2 * k + 2), .ffSubadd (2 * k + 2) (2 * k + 3)])[i]'hi = _
        rw [List.getElem_append_left hlt]
      rw [hget]; exact ih i hlt
    · by_cases hi0 : i = 2 * k + 3
      · subst hi0
        have hget : (sharedAmpDag (k + 1))[2 * k + 3]'hi = .unary (2 * k + 2) := by
          change (sharedAmpDag k ++ [.unary (2 * k + 2), .ffSubadd (2 * k + 2) (2 * k + 3)])[2 * k + 3]'hi = _
          rw [List.getElem_append_right (by omega)]
          simp [hlen]
        rw [hget]; dsimp only [QuotDagNode.wf]; omega
      · have hi1 : i = 2 * k + 4 := by omega
        subst hi1
        have hget : (sharedAmpDag (k + 1))[2 * k + 4]'hi = .ffSubadd (2 * k + 2) (2 * k + 3) := by
          change (sharedAmpDag k ++ [.unary (2 * k + 2), .ffSubadd (2 * k + 2) (2 * k + 3)])[2 * k + 4]'hi = _
          rw [List.getElem_append_right (by omega)]
          have hsub : 2 * k + 4 - (sharedAmpDag k).length = 1 := by omega
          simp [hsub]
        rw [hget]; dsimp only [QuotDagNode.wf]; exact ⟨by omega, by omega⟩

private theorem dagStrahlerFuel_prefix_eq (xs extra : List QuotDagNode) :
    ∀ f i : Nat, i < xs.length → dagStrahlerFuel (xs ++ extra) f i = dagStrahlerFuel xs f i := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro i hi
    unfold dagStrahlerFuel
    rw [List.getElem?_append_left hi]
    cases xs[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | base => rfl
      | unary c =>
        dsimp only; by_cases h : c < i
        · simp [h, ih c (by omega)]
        · simp [h]
      | flatMerge l r =>
        dsimp only; by_cases h : l < i ∧ r < i
        · simp [h, ih l (by omega), ih r (by omega)]
        · simp [h]
      | ffSubadd l r =>
        dsimp only; by_cases h : l < i ∧ r < i
        · simp [h, ih l (by omega), ih r (by omega)]
        · simp [h]

private theorem dagStrahler_prefix_eq (xs extra : List QuotDagNode) (i : Nat) (hi : i < xs.length) :
    dagStrahler (xs ++ extra) i = dagStrahler xs i :=
  dagStrahlerFuel_prefix_eq xs extra (i + 1) i hi

private theorem dagAmpMemFuel_prefix_eq (xs extra : List QuotDagNode) :
    ∀ f i j : Nat, i < xs.length → dagAmpMemFuel (xs ++ extra) f i j = dagAmpMemFuel xs f i j := by
  intro f; induction f with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro i j hi
    unfold dagAmpMemFuel
    rw [List.getElem?_append_left hi, dagStrahler_prefix_eq xs extra i hi]
    cases xs[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | base => rfl
      | unary c =>
        dsimp only; by_cases h : c < i
        · simp [h, ih c j (by omega)]
        · simp [h]
      | flatMerge l r =>
        dsimp only; by_cases h : l < i ∧ r < i
        · simp [h, ih l j (by omega), ih r j (by omega)]
        · simp [h]
      | ffSubadd l r =>
        dsimp only; by_cases h : l < i ∧ r < i
        · simp [h, ih l j (by omega), ih r j (by omega)]
        · simp [h]

private theorem dagAmpMem_prefix_eq (xs extra : List QuotDagNode) (i j : Nat) (hi : i < xs.length) :
    dagAmpMem (xs ++ extra) i j = dagAmpMem xs i j :=
  dagAmpMemFuel_prefix_eq xs extra (i + 1) i j hi

private theorem dagHasSharedAmp_prefix_eq (xs extra : List QuotDagNode) (l r : Nat)
    (hl : l < xs.length) (hr : r < xs.length) :
    dagHasSharedAmp (xs ++ extra) l r = dagHasSharedAmp xs l r := by
  unfold dagHasSharedAmp
  have hfn : (fun j => dagAmpMem (xs ++ extra) l j && dagAmpMem (xs ++ extra) r j) =
      (fun j => dagAmpMem xs l j && dagAmpMem xs r j) := by
    funext j; rw [dagAmpMem_prefix_eq xs extra l j hl, dagAmpMem_prefix_eq xs extra r j hr]
  rw [hfn]

private theorem dagOverlapFuel_prefix_eq (xs extra : List QuotDagNode) :
    ∀ f i : Nat, i < xs.length → dagOverlapFuel (xs ++ extra) f i = dagOverlapFuel xs f i := by
  intro f; induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro i hi
    unfold dagOverlapFuel
    rw [List.getElem?_append_left hi]
    cases xs[i]? with
    | none => rfl
    | some nd =>
      cases nd with
      | base => rfl
      | unary c =>
        dsimp only; by_cases h : c < i
        · simp [h, ih c (by omega)]
        · simp [h]
      | flatMerge l r =>
        dsimp only; by_cases h : l < i ∧ r < i
        · simp [h, ih l (by omega), ih r (by omega)]
        · simp [h]
      | ffSubadd l r =>
        dsimp only; by_cases h : l < i ∧ r < i
        · simp only [h, and_self, ↓reduceIte, ih l (by omega), ih r (by omega),
            dagStrahler_prefix_eq xs extra l (by omega), dagStrahler_prefix_eq xs extra r (by omega),
            dagHasSharedAmp_prefix_eq xs extra l r (by omega) (by omega)]
        · simp [h]

private theorem dagOverlap_prefix_eq (xs extra : List QuotDagNode) (i : Nat) (hi : i < xs.length) :
    dagOverlap (xs ++ extra) i = dagOverlap xs i :=
  dagOverlapFuel_prefix_eq xs extra (i + 1) i hi

private theorem log2Nat_14 : log2Nat 14 = 3 := by
  rw [log2Nat_step (by omega), show 14 / 2 = 7 by rfl,
      log2Nat_step (by omega), show 7 / 2 = 3 by rfl,
      log2Nat_step (by omega), show 3 / 2 = 1 by rfl, log2Nat_one]

theorem theorem_shared_dag_overlap_breaks_logN :
    (∀ k : Nat,
      QuotDagWF (sharedAmpDag k) ∧
      (sharedAmpDag k).length = 2 * k + 3 ∧
      dagStrahler (sharedAmpDag k) (2 * k + 2) = k + 1 ∧
      dagOverlap (sharedAmpDag k) (2 * k + 2) = k ∧
      dagStrahler (sharedAmpDag k) (2 * k + 2) - dagOverlap (sharedAmpDag k) (2 * k + 2) = 1) ∧
    (dagStrahler (sharedAmpDag 5) 12 = 6 ∧
     log2Nat ((sharedAmpDag 5).length + 1) = 3 ∧
     log2Nat ((sharedAmpDag 5).length + 1) < dagStrahler (sharedAmpDag 5) 12) := by
  have hall : ∀ k : Nat,
      dagStrahler (sharedAmpDag k) (2 * k + 2) = k + 1 ∧
      dagOverlap (sharedAmpDag k) (2 * k + 2) = k := by
    intro k; induction k with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      let top := 2 * k + 2
      have hlen : (sharedAmpDag k).length = 2 * k + 3 := sharedAmpDag_len k
      have htop_lt : top < (sharedAmpDag k).length := by omega
      have hget1 : (sharedAmpDag (k + 1))[top + 1]? = some (.unary top) := by
        change (sharedAmpDag k ++ [.unary top, .ffSubadd top (top + 1)])[top + 1]? = _
        rw [List.getElem?_append_right (by omega), show top + 1 - (sharedAmpDag k).length = 0 by omega]; rfl
      have hget2 : (sharedAmpDag (k + 1))[top + 2]? = some (.ffSubadd top (top + 1)) := by
        change (sharedAmpDag k ++ [.unary top, .ffSubadd top (top + 1)])[top + 2]? = _
        rw [List.getElem?_append_right (by omega), show top + 2 - (sharedAmpDag k).length = 1 by omega]; rfl
      have hst_top : dagStrahler (sharedAmpDag (k + 1)) top = k + 1 := by
        change dagStrahler (sharedAmpDag k ++ [.unary top, .ffSubadd top (top + 1)]) top = _
        rw [dagStrahler_prefix_eq (sharedAmpDag k) _ top htop_lt]; exact ih.1
      have hst_un : dagStrahler (sharedAmpDag (k + 1)) (top + 1) = k + 1 := by
        rw [dagStrahler_unary _ (top + 1) top hget1 (Nat.lt_succ_self top)]; exact hst_top
      have hst_new : dagStrahler (sharedAmpDag (k + 1)) (2 * (k + 1) + 2) = k + 2 := by
        rw [show 2 * (k + 1) + 2 = top + 2 by omega,
            dagStrahler_ffSubadd _ (top + 2) top (top + 1) hget2 (by omega) (by omega),
            hst_top, hst_un, if_pos rfl]
      have hov_top : dagOverlap (sharedAmpDag (k + 1)) top = k := by
        change dagOverlap (sharedAmpDag k ++ [.unary top, .ffSubadd top (top + 1)]) top = _
        rw [dagOverlap_prefix_eq (sharedAmpDag k) _ top htop_lt]; exact ih.2
      have hov_un : dagOverlap (sharedAmpDag (k + 1)) (top + 1) = k := by
        rw [dagOverlap_unary _ (top + 1) top hget1 (Nat.lt_succ_self top)]; exact hov_top
      have hmem_top : dagAmpMem (sharedAmpDag (k + 1)) top top = true :=
        dagAmpMem_self _ top (by omega)
      have hmem_un : dagAmpMem (sharedAmpDag (k + 1)) (top + 1) top = true := by
        rw [dagAmpMem_unary _ (top + 1) top top hget1 (Nat.lt_succ_self top), hmem_top, Bool.or_true]
      have hsh : dagHasSharedAmp (sharedAmpDag (k + 1)) top (top + 1) = true := by
        unfold dagHasSharedAmp
        apply List.any_eq_true.mpr
        refine ⟨top, List.mem_range.mpr (by omega), ?_⟩
        simp [hmem_top, hmem_un]
      have hov_new : dagOverlap (sharedAmpDag (k + 1)) (2 * (k + 1) + 2) = k + 1 := by
        rw [show 2 * (k + 1) + 2 = top + 2 by omega,
            dagOverlap_ffSubadd _ (top + 2) top (top + 1) hget2 (by omega) (by omega),
            hst_top, hst_un, hsh, hov_top, hov_un, Nat.max_self]
        simp
      exact ⟨hst_new, hov_new⟩
  have hlog14 : log2Nat ((sharedAmpDag 5).length + 1) = 3 := by
    rw [sharedAmpDag_len 5]; exact log2Nat_14
  refine ⟨fun k => ⟨sharedAmpDag_wf k, sharedAmpDag_len k, (hall k).1, (hall k).2, by
    rw [(hall k).1, (hall k).2]; omega⟩, ?_⟩
  exact ⟨(hall 5).1, hlog14, by rw [(hall 5).1, hlog14]; omega⟩

-- =============================================================================
-- 7C. Pure-Kernel Certification of Sprint 55B Balanced `st = 2` Real-`LS10` Witness,
--     Closed-UTLC `BalNest` / `SharedNest` ASTs, & `.affineRepeat` Self-Squaring Collapse!
-- =============================================================================

def bal55_ll_segs : List Seg :=
  [⟨⟨0, -7⟩, 2⟩, ⟨⟨0, -7⟩, 1⟩, ⟨⟨2, -6⟩, 0⟩, ⟨⟨0, -7⟩, 3⟩, ⟨⟨0, -8⟩, 4⟩, ⟨⟨0, -11⟩, 5⟩,
   ⟨⟨0, -12⟩, 6⟩, ⟨⟨1, -12⟩, 7⟩, ⟨⟨0, -11⟩, 8⟩, ⟨⟨0, -9⟩, 7⟩, ⟨⟨0, -11⟩, 4⟩, ⟨⟨0, -12⟩, 5⟩,
   ⟨⟨0, -12⟩, 6⟩, ⟨⟨0, -10⟩, 5⟩, ⟨⟨4, -12⟩, 4⟩, ⟨⟨0, -12⟩, 3⟩, ⟨⟨1, -11⟩, 2⟩, ⟨⟨2, -9⟩, 1⟩,
   ⟨⟨0, -6⟩, 0⟩, ⟨⟨0, -6⟩, 1⟩, ⟨⟨0, -7⟩, -1⟩, ⟨⟨0, -7⟩, -2⟩, ⟨⟨2, -6⟩, -3⟩, ⟨⟨0, -2⟩, -2⟩,
   ⟨⟨0, -1⟩, 1⟩]

def bal55_lr_segs : List Seg :=
  [⟨⟨32, -6⟩, -1⟩, ⟨⟨0, -7⟩, 0⟩, ⟨⟨2, -7⟩, 1⟩, ⟨⟨0, -5⟩, -2⟩, ⟨⟨0, -5⟩, -3⟩, ⟨⟨0, -7⟩, -4⟩,
   ⟨⟨0, -7⟩, -5⟩, ⟨⟨1, -6⟩, -6⟩, ⟨⟨0, -4⟩, -7⟩, ⟨⟨0, -3⟩, -6⟩, ⟨⟨0, -8⟩, -3⟩, ⟨⟨0, -8⟩, -4⟩,
   ⟨⟨0, -7⟩, -5⟩, ⟨⟨0, -6⟩, -4⟩, ⟨⟨4, -9⟩, -3⟩, ⟨⟨0, -10⟩, -2⟩, ⟨⟨1, -10⟩, -1⟩, ⟨⟨2, -9⟩, 0⟩,
   ⟨⟨0, -7⟩, 1⟩, ⟨⟨0, -6⟩, 0⟩, ⟨⟨0, -9⟩, 2⟩, ⟨⟨0, -10⟩, 3⟩, ⟨⟨2, -10⟩, 4⟩, ⟨⟨0, -5⟩, 3⟩,
   ⟨⟨0, -1⟩, 1⟩]

def bal55_rl_segs : List Seg :=
  [⟨⟨0, -7⟩, 2⟩, ⟨⟨0, -7⟩, 1⟩, ⟨⟨0, -8⟩, 2⟩, ⟨⟨0, -8⟩, 4⟩, ⟨⟨0, -7⟩, 2⟩, ⟨⟨0, -5⟩, 0⟩,
   ⟨⟨0, -7⟩, -1⟩, ⟨⟨0, -8⟩, 0⟩, ⟨⟨0, -8⟩, 1⟩, ⟨⟨0, -8⟩, 2⟩, ⟨⟨0, -8⟩, 3⟩, ⟨⟨4, -10⟩, 5⟩,
   ⟨⟨0, -10⟩, 6⟩, ⟨⟨6, -11⟩, 4⟩, ⟨⟨0, -11⟩, 3⟩, ⟨⟨1, -10⟩, 2⟩, ⟨⟨2, -8⟩, 1⟩, ⟨⟨0, -7⟩, 2⟩,
   ⟨⟨0, -6⟩, 1⟩, ⟨⟨0, -7⟩, 2⟩, ⟨⟨0, -7⟩, 0⟩, ⟨⟨0, -7⟩, -1⟩, ⟨⟨2, -6⟩, -2⟩, ⟨⟨0, -2⟩, -1⟩,
   ⟨⟨0, -1⟩, 1⟩]

def bal55_rr_segs : List Seg :=
  [⟨⟨0, 0⟩, -1⟩, ⟨⟨0, -5⟩, -2⟩, ⟨⟨0, -6⟩, -1⟩, ⟨⟨0, -6⟩, -2⟩, ⟨⟨0, -4⟩, -4⟩, ⟨⟨0, -5⟩, -2⟩,
   ⟨⟨0, -5⟩, 0⟩, ⟨⟨0, -8⟩, 1⟩, ⟨⟨0, -8⟩, 0⟩, ⟨⟨0, -7⟩, -1⟩, ⟨⟨0, -6⟩, -2⟩, ⟨⟨0, -5⟩, -3⟩,
   ⟨⟨0, -3⟩, -4⟩, ⟨⟨0, -7⟩, -3⟩, ⟨⟨0, -6⟩, -4⟩, ⟨⟨6, -9⟩, -2⟩, ⟨⟨0, -10⟩, -1⟩, ⟨⟨1, -10⟩, 0⟩,
   ⟨⟨2, -9⟩, 1⟩, ⟨⟨0, -7⟩, 0⟩, ⟨⟨0, -7⟩, 1⟩, ⟨⟨0, -7⟩, 0⟩, ⟨⟨0, -9⟩, 2⟩, ⟨⟨0, -10⟩, 3⟩,
   ⟨⟨2, -10⟩, 4⟩, ⟨⟨0, -5⟩, 3⟩, ⟨⟨0, -1⟩, 1⟩]

def bal55_ll : PAHomeo := ⟨simplifySegs bal55_ll_segs, simplifySegs_canonical _⟩
def bal55_lr : PAHomeo := ⟨simplifySegs bal55_lr_segs, simplifySegs_canonical _⟩
def bal55_rl : PAHomeo := ⟨simplifySegs bal55_rl_segs, simplifySegs_canonical _⟩
def bal55_rr : PAHomeo := ⟨simplifySegs bal55_rr_segs, simplifySegs_canonical _⟩

def bal55_treeDeriv : QuotDeriv :=
  .comp (.comp (.atom bal55_ll) (.atom bal55_lr))
        (.comp (.atom bal55_rl) (.atom bal55_rr))

def utWrapGadget (bc : UTTerm) : UTTerm :=
  .lam (.app (.app bc (.app utSwapApp (.var 0))) utI)

def utBalNestK1 : UTTerm :=
  .app (utWrapGadget (.app utG1a (.app utG1c utCoreUA))) utKI3

def utSharedNestSqStep (body : UTTerm) : UTTerm :=
  .app (.lam body)
       (.lam (.app (.app (.app (.var 1) (.app (.var 1) utCoreUA)) (.app utSwapApp (.var 0))) utI))

def utSharedNestSqK1 : UTTerm :=
  .app (.lam (utSharedNestSqStep (.app (.var 0) utKI3))) utUA

def utSharedNestCantStep (hTerm body : UTTerm) : UTTerm :=
  .app (.lam body)
       (.lam (.app (.app (.app (.var 1) (.app hTerm (.app (.var 1) utCoreUA))) (.app utSwapApp (.var 0))) utI))

def utSharedNestCantK1 : UTTerm :=
  .app (.lam (utSharedNestCantStep utUB (.app (.var 0) utKI3))) utUA

set_option maxRecDepth 32768 in
theorem theorem_track55b_closed_utlc_and_balanced_kernel_witness :
    utBalNestK1.isClosed = true ∧
    utSharedNestSqK1.isClosed = true ∧
    utSharedNestCantK1.isClosed = true ∧
    (bal55_ll.pieces = 26 ∧ bal55_lr.pieces = 26 ∧ bal55_rl.pieces = 26 ∧ bal55_rr.pieces = 28 ∧
     (bal55_ll.comp bal55_lr).pieces = 50 ∧
     (bal55_rl.comp bal55_rr).pieces = 51 ∧
     bal55_treeDeriv.eval.pieces = 82 ∧
     bal55_treeDeriv.ddStrahler rawPieceMeasure 8 0 = 2 ∧
     bal55_treeDeriv.ddSuperAdd rawPieceMeasure 0 = 0) ∧
    ((SegSLP.ofPA ffD8_w1).affineRepeatSLP 0 0 16).size = (SegSLP.ofPA ffD8_w1).size + 1 ∧
    (∀ (T : TwoTierFFMeasure) (delta C : Nat),
      (iterSelfSquareDeriv ffD8_w1 4).ddStrahlerTwoTier T delta C = 0) ∧
    (dagStrahler (sharedAmpDag 5) 12 = 6 ∧
     dagOverlap (sharedAmpDag 5) 12 = 5 ∧
     log2Nat ((sharedAmpDag 5).length + 1) = 3) := by
  refine ⟨by decide, by decide, by decide,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
          rfl,
          fun T delta C => (theorem_two_tier_self_square_and_shift_zero_strahler T delta C).1 ffD8_w1 4,
          ⟨(theorem_shared_dag_overlap_breaks_logN.1 5).2.2.1,
           (theorem_shared_dag_overlap_breaks_logN.1 5).2.2.2.1,
           theorem_shared_dag_overlap_breaks_logN.2.2.1⟩⟩

-- =============================================================================
-- 7D. Grand Track 55B Master Capstone (ZERO `Classical.choice` — `[propext, Quot.sound]` ONLY!)
-- =============================================================================

theorem track55b_two_tier_strahler_quasipoly_master :
    (∀ (T : TwoTierFFMeasure) (delta C : Nat) (f : PAHomeo) (k : Nat),
      (iterSelfSquareDeriv f k).ddStrahlerTwoTier T delta C = 0) ∧
    (∀ C0 d : Nat, ∃ N : Nat, 2 ≤ N ∧ C0 * N ^ d < N ^ (log2Nat (log2Nat N))) ∧
    ((∀ (nodes : List QuotDagNode), QuotDagWF nodes → ∀ i < nodes.length,
        dagStrahler nodes i ≤ log2Nat (nodes.length + 1) + dagOverlap nodes i) ∧
     (∀ k : Nat,
        QuotDagWF (sharedAmpDag k) ∧
        (sharedAmpDag k).length = 2 * k + 3 ∧
        dagStrahler (sharedAmpDag k) (2 * k + 2) = k + 1 ∧
        dagOverlap (sharedAmpDag k) (2 * k + 2) = k)) ∧
    (bal55_treeDeriv.eval.pieces = 82 ∧
     bal55_treeDeriv.ddStrahler rawPieceMeasure 8 0 = 2 ∧
     bal55_treeDeriv.ddSuperAdd rawPieceMeasure 0 = 0 ∧
     utBalNestK1.isClosed = true ∧
     utSharedNestSqK1.isClosed = true ∧
     utSharedNestCantK1.isClosed = true) ∧
    (∀ (T : TwoTierFFMeasure) (delta C B n u maxR : Nat),
      T.muFF PAHomeo.id ≤ B → T.muFF PAHomeo.xGen ≤ B → T.muFF PAHomeo.xInv ≤ B →
      ∀ (realize : ∀ f : PAHomeo, { H : HierSegSLP // H.toPA = f ∧ H.nodeBound ≤ T.mu f ∧ H.compile.maxReps ≤ maxR })
        (t : UTTerm) (withNfrc : Bool) (netU : LS10Net SymDag) (decs : List LS10Decision),
      let ops := realizedSymWireOps (fun f => ⟨(realize f).val.compile,
        by rw [(theorem_hierSegSLP_compile_sound (realize f).val).2.1, (realize f).property.1]⟩)
      ls10Run ops u (ls10CompileNet ops t withNfrc) = some (netU, decs) →
      netMaxHeight (ls10CompileNet ops t withNfrc) ≤ 22 * n →
      let A := max (max B (T.effDelta delta)) (max C 2)
      let R := 2 * T.c_comp
      let L := log2Nat (n + u + 1) + 1
      let logR_eval := log2Nat (maxR + 1) + 2
      ls10Run paWireOps u (ls10CompileNet paWireOps t withNfrc) = some (netU.mapW SymDag.toPA, decs) ∧
      (∀ K : Nat, netMaxDDStrahlerTwoTier T delta C netU ≤ K →
        ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
          (realize d.toPA).val.compile.size ≤ A * (22 * (n + u) + 1) ^ (K + 1) * R ^ K + T.c_tier1) ∧
      (∀ c K : Nat, netMaxDDStrahlerTwoTier T delta C netU ≤ c * log2Nat (n + u + 1) + K →
        let Q := (c + K + 1) * (log2Nat R + 9)
        let qpSz := A * 2 ^ (Q * L * L) + T.c_tier1
        ∀ d : SymDag, (∃ nd ∈ netU.nodes, nd.wire = d) ∨ (∃ e ∈ netU.mates, e.2.2 = d) →
          (realize d.toPA).val.compile.size ≤ qpSz ∧
          (realize d.toPA).val.compile.totalEvalSteps ≤ 4 * qpSz * logR_eval + 1)) := by
  refine ⟨fun T delta C f k => (theorem_two_tier_self_square_and_shift_zero_strahler T delta C).1 f k,
          theorem_loglog_superpolynomial_separation,
          ⟨theorem_no_shared_ff_amp_implies_strahler_le_logN.1,
           fun k => ⟨(theorem_shared_dag_overlap_breaks_logN.1 k).1,
                     (theorem_shared_dag_overlap_breaks_logN.1 k).2.1,
                     (theorem_shared_dag_overlap_breaks_logN.1 k).2.2.1,
                     (theorem_shared_dag_overlap_breaks_logN.1 k).2.2.2.1⟩⟩,
          ⟨theorem_track55b_closed_utlc_and_balanced_kernel_witness.2.2.2.1.2.2.2.2.2.2.1,
           theorem_track55b_closed_utlc_and_balanced_kernel_witness.2.2.2.1.2.2.2.2.2.2.2.1,
           theorem_track55b_closed_utlc_and_balanced_kernel_witness.2.2.2.1.2.2.2.2.2.2.2.2,
           theorem_track55b_closed_utlc_and_balanced_kernel_witness.1,
           theorem_track55b_closed_utlc_and_balanced_kernel_witness.2.1,
           theorem_track55b_closed_utlc_and_balanced_kernel_witness.2.2.1⟩,
          fun T delta C B n u maxR hid hxg hxi realize t withNfrc netU decs htr hh0 => ?_⟩
  have hcap := theorem_two_tier_ff_strahler_poly_and_quasipoly T delta C B n u maxR
    hid hxg hxi realize t withNfrc netU decs htr hh0
  exact ⟨hcap.1,
         fun K hK d hd => (hcap.2.1 K hK d hd).2.2.1,
         fun c K hlog d hd => ⟨(hcap.2.2.2 c K hlog d hd).2.2.1, (hcap.2.2.2 c K hlog d hd).2.2.2⟩⟩

end S8S10.TwoTierStrahlerQuasiPolyAndSiege
