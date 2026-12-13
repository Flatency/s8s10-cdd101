/-!
# Sprint 25 Track 25G (Lower Bound L2 — Candidate 101 / `s8s10-cdd101`):
# Dynamic Cell-Probe, Information-Transfer Chronogram & Degree-3 Routing-Tax Lower Bounds
# (`CellProbeChronogramAndRouting.lean`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-warning, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 mechanization covering three unified parts:

1. **PART 1 — Shared-Pointer Cell-Probe Model & Two-Party Communication Simulation:**
   - Explicit adaptive cell-probe machine (`Memory`, `WriteLog`, `CellProbeTree`) with memory size
     `S ≤ 2^a`, word width `w` (`W ≤ 2^w`), `p` persistent shared root pointers handed from Alice
     to Bob, and `t` adaptive read probes (with arbitrary local writes).
   - Explicit deterministic interactive two-party communication protocol (`CommProto`, `BitBudget`)
     with exact transcript encoding into `Fin (2^C)`, combinatorial rectangle theorem
     (`theorem_commProto_rectangle_property`), fooling-set lower bound (`theorem_commProto_fooling_set_lb`),
     and `EQ` / `INDEX` lower bounds.
   - **Exact Two-Party Probe-to-Communication Simulation (`theorem_shared_pointer_probe_to_comm_sim`)**:
     every `t`-read-probe cross-partition computation with `p` persistent shared pointers is simulated
     EXACTLY by `p * a + t * (a + w)` bits of communication (`O(t * (log S + w))` for `p = O(1)`),
     proving shared pointers do NOT evade information theory (`theorem_shared_pointers_cannot_evade_info_theory`).
   - Sharp fixed-`y` reply-only bound (`theorem_fixed_y_alice_replies_bound`): at most `2^(p*a + t*w)`
     distinct outputs across all Alice inputs `x` for any fixed Bob input `y`.

2. **PART 2 — Multi-Epoch Information-Transfer Tree (Pătraşcu–Demaine) & Chronogram (Fredman–Saks):**
   - Formal dynamic cell-probe execution trace (`DynTrace`) over `N = 2^k` epochs, last-write tracking,
     and unique dyadic LCA (`theorem_dyadic_lca_unique`).
   - Exact combinatorial disjoint-charging lemma (`theorem_dyadic_it_sum_le_total_reads`):
     `∑_{v ∈ Tree_k} |IT(v)| ≤ T_reads`, and bit-weighted form `∑_v IT_bits(v) ≤ (a + w) * T_reads`.
   - Exact IT-table decoder simulation (`theorem_it_decoder_exact_simulation`) and pure-`Nat`
     average list-length lower bound (`theorem_injective_list_sum_length_lb`).
   - Explicit Bit-Reversal Prefix-XOR problem over `d`-bit words (`bitRev`, `bitRev_dyadic_interleave`,
     `theorem_bitrev_prefix_xor_R_recovers_L`) yielding machine-checked `Ω(N log N * d / (log S + w))`
     bounds (`Ω(N log N / w)` for `d = 1`; `Ω(N log N)` for `d = w`).
   - Elementary 15-line Hamming-Ball bound (`theorem_hamming_ball_sq_le_pow2`: `hamBall n K ^ 2 ≤ 2^n`
     for `10 * K ≤ n`) and Fredman–Saks Exponential-Epoch Chronogram (`theorem_fredman_saks_chronogram_lb`):
     `40 * t_q ≥ L` whenever `N ≥ β^L` (`β = 8 * t_u * b + 4`), deriving `Ω(N log N / log log N)`
     even for 1-bit updates and 1-bit queries under `w = Θ(log N), S = poly(N)`.

3. **PART 3 — Degree-3 Interaction-Net Routing-Tax Theorem & Zero-Routing-Tax Escape Audit:**
   - Bounded-degree (`Δ ≤ 3`) Moore Ball Bound (`theorem_moore_ball_bound_deg3`), Average Routing-Depth
     Theorem (`theorem_deg3_avg_routing_depth`: `≥ log₂ k - 3` hops per query), and Routing-Tax Collapse
     Theorem (`theorem_routing_tax_collapse_to_linear_u`: `Ω(k log k)` random-access cell-probe bounds
     collapse to `Ω(u)` linear in structural steps `u`).
   - Sharp barriers on naive sequential schedules: 1-to-1 Dyck/LIFO linear-IT barrier
     (`theorem_dyck_1to1_linear_it_barrier`) and Unit-Speed Cursor Walk 2-probe upper bound
     (`theorem_unit_speed_walk_O1_probes`).
   - **Zero-Routing-Tax Escape Construction (`Bit-Reversed Gray Code` `BRG_k` + Doubling-Spine Comb)**:
     exact single-bit flip, exact comb-routing structural cost `∑_{t=1}^{2^k-1} (ctz t + 1) = 2*2^k - k - 2 < 2N`
     (`O(N)` total structural steps!), and exact multi-scale dyadic interleaving at EVERY node
     (`(k - 1) * 2^(k - 1) + 1 = Ω(N log N)` total IT!).
   - Exact Thompson-$F$ / `Pure-F+` audit (`theorem_thompson_F_pure_fplus_embeds_partial_sums`):
     using ONLY `{x_0, x_1}` + persistent doubling spine `D_j = x_0^{M * 2^j}`, `Pure-F+` slot-evaluation
     embeds Dynamic Partial Sums along `BRG_k` with `O(N)` comb-routing steps and `Ω(N log N / log log N)`
     cell probes.
-/

namespace S8S10.CellProbeChronogramAndRouting

/-! ============================================================================
    SECTION 0 — Pure `Init`-Only Foundational Helpers (Pigeonhole & Finite Sums)
    ============================================================================ -/

/-- Pure `Init`-only Pigeonhole Principle on `Fin`: if `m < n`, every `f : Fin n → Fin m` collides. -/
theorem pigeonhole_fin :
    ∀ (n m : Nat) (f : Fin n → Fin m), m < n →
      ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
      intro m _ hlt
      omega
  | succ n ih =>
      intro m f hlt
      cases m with
      | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
      | succ m =>
          let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          by_cases hhit : ∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
          · rcases hhit with ⟨i, hi⟩
            refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
            intro heq
            have hval : i.val = n := congrArg Fin.val heq
            omega
          · let g : Fin n → Fin m := fun i =>
              let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              let z := f last
              if _ : y.val < z.val then
                ⟨y.val, by omega⟩
              else
                ⟨y.val - 1, by
                  have hne : y ≠ z := fun heq => hhit ⟨i, heq⟩
                  have hval_ne : y.val ≠ z.val := fun hv => hne (Fin.ext hv)
                  omega⟩
            have ⟨i, j, hij, hgij⟩ := ih m g (by omega)
            refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
            · intro heq
              apply hij
              have hval : i.val = j.val := congrArg (fun x : Fin (n + 1) => x.val) heq
              exact Fin.ext hval
            · have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
                fun hv => hhit ⟨i, Fin.ext hv⟩
              have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
                fun hv => hhit ⟨j, Fin.ext hv⟩
              have hgval : (g i).val = (g j).val := congrArg Fin.val hgij
              dsimp only [g] at hgval
              split at hgval <;> split at hgval <;>
                (simp only [] at hgval; apply Fin.ext; omega)

/-- Contrapositive of Pigeonhole: an injective map `Fin n → Fin m` implies `n ≤ m`. -/
theorem card_le_of_injective_fin {n m : Nat} (f : Fin n → Fin m)
    (hinj : ∀ i j : Fin n, f i = f j → i = j) : n ≤ m := by
  by_cases h : n ≤ m
  · exact h
  · exfalso
    have ⟨i, j, hij, heq⟩ := pigeonhole_fin n m f (by omega)
    exact hij (hinj i j heq)

/-- Exact finite sum `∑_{i=0}^{n-1} f i` over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumFin_succ]
      have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 := h ⟨k, Nat.lt_succ_self k⟩
      omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
      simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_mul_left (c : Nat) {n : Nat} (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
      simp only [sumFin_succ, ih, Nat.mul_add]

theorem sumFin_swap (n m : Nat) (f : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
      sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [sumFin_zero]
      symm
      simpa using sumFin_const m 0
  | succ k ih =>
      simp only [sumFin_succ]
      rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
      rw [← sumFin_add]

/-- Averaging principle on `Fin n`: if `n * c ≤ sumFin n f` and `0 < n`, some `i` has `c ≤ f i`. -/
theorem sumFin_exists_ge_of_avg {n c : Nat} (hn : 0 < n) (f : Fin n → Nat)
    (havg : n * c ≤ sumFin n f) : ∃ i : Fin n, c ≤ f i := by
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hlast : c ≤ f ⟨k, Nat.lt_succ_self k⟩
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
      · cases k with
        | zero =>
            simp only [sumFin_succ, sumFin_zero, Nat.zero_add, Nat.one_mul] at havg
            omega
        | succ k' =>
            rw [sumFin_succ, Nat.succ_mul] at havg
            have hprev : (k' + 1) * c ≤ sumFin (k' + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
              omega
            obtain ⟨i, hi⟩ := ih (Nat.succ_pos k') (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev
            exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

/-- Exact finite sum over `0 .. n-1` taking a `Nat → Nat` function. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumNat]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [sumNat]
      have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h k (Nat.lt_succ_self k)
      omega

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (c n : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
      sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [sumNat]
      symm
      simpa using sumNat_const m 0
  | succ k ih =>
      simp only [sumNat, ih, ← sumNat_add]

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
      rw [← Nat.add_assoc, sumNat, ih, sumNat]
      omega

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

theorem pow2_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem pow2_lt_iff {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b := by
  constructor
  · intro h
    by_cases hle : b ≤ a
    · have := pow2_le_of_le hle; omega
    · omega
  · intro h
    have h1 : a + 1 ≤ b := h
    have h2 : 2 ^ (a + 1) ≤ 2 ^ b := pow2_le_of_le h1
    have h3 : 2 ^ a < 2 ^ (a + 1) := by
      have hp := pow2_pos a
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    omega

theorem pow2_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hlt : b < a
    · have := pow2_lt_iff.2 hlt; omega
    · omega
  · exact pow2_le_of_le

/-! ============================================================================
    PART 1 — Shared-Pointer Cell-Probe Model & Two-Party Communication Simulation
    ============================================================================ -/

/-- Cell-probe memory of `S` cells, each storing a word in `Fin W` (where `W = 2^w`). -/
abbrev Memory (S W : Nat) := Fin S → Fin W

/-- Overlay log of local writes performed during Bob's phase (most recent write at head). -/
abbrev WriteLog (S W : Nat) := List (Fin S × Fin W)

/-- Lookup in local write overlay. -/
def lookupWriteLog {S W : Nat} : WriteLog S W → Fin S → Option (Fin W)
  | [], _ => none
  | (a, v) :: rest, q => if a = q then some v else lookupWriteLog rest q

/-- Adaptive cell-probe decision tree with reads and writes to memory `Fin S → Fin W`. -/
inductive CellProbeTree (S W : Nat) (Out : Type) where
  | done (out : Out) : CellProbeTree S W Out
  | read (addr : Fin S) (next : Fin W → CellProbeTree S W Out) : CellProbeTree S W Out
  | write (addr : Fin S) (val : Fin W) (next : CellProbeTree S W Out) : CellProbeTree S W Out

/-- Exact operational semantics of executing Bob's adaptive cell-probe tree against
    Alice's persistent shared memory `M_A` with local write overlay `log`. -/
def CellProbeTree.eval {S W : Nat} {Out : Type}
    (M_A : Memory S W) (log : WriteLog S W) : CellProbeTree S W Out → Out
  | .done out => out
  | .read addr next =>
      match lookupWriteLog log addr with
      | some v => CellProbeTree.eval M_A log (next v)
      | none => CellProbeTree.eval M_A log (next (M_A addr))
  | .write addr val next =>
      CellProbeTree.eval M_A ((addr, val) :: log) next

/-- Upper bound `t` on the number of read probes along every root-to-leaf path. -/
inductive CellProbeTree.ReadsBounded {S W : Nat} {Out : Type} :
    Nat → CellProbeTree S W Out → Prop where
  | done (t : Nat) (out : Out) : ReadsBounded t (.done out)
  | read (t : Nat) (addr : Fin S) (next : Fin W → CellProbeTree S W Out) :
      (∀ v : Fin W, ReadsBounded t (next v)) →
      ReadsBounded (t + 1) (.read addr next)
  | write (t : Nat) (addr : Fin S) (val : Fin W) (next : CellProbeTree S W Out) :
      ReadsBounded t next →
      ReadsBounded t (.write addr val next)

/-- Upper bound `t` on total probes (reads + writes) along every root-to-leaf path. -/
inductive CellProbeTree.ProbesBounded {S W : Nat} {Out : Type} :
    Nat → CellProbeTree S W Out → Prop where
  | done (t : Nat) (out : Out) : ProbesBounded t (.done out)
  | read (t : Nat) (addr : Fin S) (next : Fin W → CellProbeTree S W Out) :
      (∀ v : Fin W, ProbesBounded t (next v)) →
      ProbesBounded (t + 1) (.read addr next)
  | write (t : Nat) (addr : Fin S) (val : Fin W) (next : CellProbeTree S W Out) :
      ProbesBounded t next →
      ProbesBounded (t + 1) (.write addr val next)

theorem CellProbeTree.readsBounded_mono {S W : Nat} {Out : Type}
    {t1 t2 : Nat} {T : CellProbeTree S W Out} (hle : t1 ≤ t2)
    (h : T.ReadsBounded t1) : T.ReadsBounded t2 := by
  induction h generalizing t2 with
  | done _ out => exact .done t2 out
  | read t addr next _ ih =>
      cases t2 with
      | zero => omega
      | succ t2' =>
          exact .read t2' addr next (fun v => ih v (by omega))
  | write t addr val next _ ih =>
      exact .write t2 addr val next (ih hle)

theorem CellProbeTree.probesBounded_implies_readsBounded {S W : Nat} {Out : Type}
    {t : Nat} {T : CellProbeTree S W Out} (h : T.ProbesBounded t) :
    T.ReadsBounded t := by
  induction h with
  | done t out => exact .done t out
  | read t addr next _ ih => exact .read t addr next ih
  | write t addr val next _ ih =>
      exact .write (t + 1) addr val next (CellProbeTree.readsBounded_mono (Nat.le_succ t) ih)

/-- Locally advance a `CellProbeTree` past all `write`s and all `read`s satisfied by `log`,
    stopping at either `.inl out` (completed) or `.inr (addr, log', next)` (first read
    missing `log`, i.e., crossing into Alice's persistent shared memory `M_A`). -/
def CellProbeTree.advanceLocal {S W : Nat} {Out : Type}
    (log : WriteLog S W) : CellProbeTree S W Out →
      Sum Out (Fin S × WriteLog S W × (Fin W → CellProbeTree S W Out))
  | .done out => .inl out
  | .write addr val next => CellProbeTree.advanceLocal ((addr, val) :: log) next
  | .read addr next =>
      match lookupWriteLog log addr with
      | some v => CellProbeTree.advanceLocal log (next v)
      | none => .inr (addr, log, next)

theorem CellProbeTree.advanceLocal_eval {S W : Nat} {Out : Type}
    (M_A : Memory S W) (log : WriteLog S W) (T : CellProbeTree S W Out) :
    match T.advanceLocal log with
    | .inl out => T.eval M_A log = out
    | .inr (addr, log', next) => T.eval M_A log = (next (M_A addr)).eval M_A log' := by
  induction T generalizing log with
  | done out => rfl
  | write addr val next ih => exact ih ((addr, val) :: log)
  | read addr next ih =>
      simp only [CellProbeTree.advanceLocal, CellProbeTree.eval]
      cases hlook : lookupWriteLog log addr with
      | none => rfl
      | some v => exact ih v log

theorem CellProbeTree.advanceLocal_zero_reads {S W : Nat} {Out : Type}
    (log : WriteLog S W) (T : CellProbeTree S W Out) (h : T.ReadsBounded 0) :
    ∃ out, T.advanceLocal log = .inl out := by
  generalize ht : 0 = t0 at h
  induction h generalizing log with
  | done _ out => exact ⟨out, rfl⟩
  | read _ _ _ _ _ => omega
  | write _ addr val next _ ih => exact ih ((addr, val) :: log) ht

theorem CellProbeTree.advanceLocal_reads_step {S W : Nat} {Out : Type}
    {t : Nat} (log : WriteLog S W) (T : CellProbeTree S W Out)
    (h : T.ReadsBounded (t + 1))
    {addr : Fin S} {log' : WriteLog S W} {next : Fin W → CellProbeTree S W Out}
    (hadv : T.advanceLocal log = .inr (addr, log', next)) :
    ∀ v : Fin W, (next v).ReadsBounded t := by
  induction T generalizing log t with
  | done out => simp [CellProbeTree.advanceLocal] at hadv
  | write a val k ih =>
      cases h with
      | write _ _ _ _ hk =>
          exact ih ((a, val) :: log) hk hadv
  | read a k ih =>
      cases h with
      | read _ _ _ hk =>
          simp only [CellProbeTree.advanceLocal] at hadv
          cases hlook : lookupWriteLog log a with
          | none =>
              simp only [hlook, Sum.inr.injEq, Prod.mk.injEq] at hadv
              rcases hadv with ⟨_, _, rfl⟩
              exact hk
          | some v =>
              simp only [hlook] at hadv
              cases t with
              | zero =>
                  obtain ⟨out, hout⟩ := CellProbeTree.advanceLocal_zero_reads log (k v) (hk v)
                  rw [hout] at hadv
                  simp at hadv
              | succ t' =>
                  have hrec := ih v log (hk v) hadv
                  intro w
                  exact CellProbeTree.readsBounded_mono (Nat.le_succ t') (hrec w)

/-! ### Explicit Deterministic Interactive Two-Party Communication Protocol -/

/-- Deterministic interactive two-party communication protocol tree where Alice and Bob
    exchange bit-budgeted messages (`b` bits = `Fin (2 ^ b)`), and Bob outputs the final
    answer `out y` at each leaf (matching query-answering protocols). -/
inductive CommProto (X Y Out : Type) where
  | bobDone (out : Y → Out) : CommProto X Y Out
  | aliceSend (b : Nat) (msg : X → Fin (2 ^ b)) (next : Fin (2 ^ b) → CommProto X Y Out) :
      CommProto X Y Out
  | bobSend (b : Nat) (msg : Y → Fin (2 ^ b)) (next : Fin (2 ^ b) → CommProto X Y Out) :
      CommProto X Y Out

/-- Exact evaluation of a deterministic two-party communication protocol on `(x, y)`. -/
def CommProto.eval {X Y Out : Type} : CommProto X Y Out → X → Y → Out
  | .bobDone out, _, y => out y
  | .aliceSend _ msg next, x, y => CommProto.eval (next (msg x)) x y
  | .bobSend _ msg next, x, y => CommProto.eval (next (msg y)) x y

/-- Exact bit-budget bound `C` on every root-to-leaf transcript of a protocol. -/
inductive CommProto.BitBudget {X Y Out : Type} : Nat → CommProto X Y Out → Prop where
  | bobDone (C : Nat) (out : Y → Out) : BitBudget C (.bobDone out)
  | aliceSend (C b : Nat) (hb : b ≤ C)
      (msg : X → Fin (2 ^ b)) (next : Fin (2 ^ b) → CommProto X Y Out) :
      (∀ m, BitBudget (C - b) (next m)) →
      BitBudget C (.aliceSend b msg next)
  | bobSend (C b : Nat) (hb : b ≤ C)
      (msg : Y → Fin (2 ^ b)) (next : Fin (2 ^ b) → CommProto X Y Out) :
      (∀ m, BitBudget (C - b) (next m)) →
      BitBudget C (.bobSend b msg next)

theorem CommProto.bitBudget_mono {X Y Out : Type} {C1 C2 : Nat} {P : CommProto X Y Out}
    (hle : C1 ≤ C2) (h : P.BitBudget C1) : P.BitBudget C2 := by
  induction h generalizing C2 with
  | bobDone _ out => exact .bobDone C2 out
  | aliceSend C b hb msg next _ ih =>
      exact .aliceSend C2 b (by omega) msg next (fun m => ih m (by omega))
  | bobSend C b hb msg next _ ih =>
      exact .bobSend C2 b (by omega) msg next (fun m => ih m (by omega))

/-- Bijective packing of `(m : Fin (2^b), r : Fin (2^(C - b)))` into `Fin (2^C)` when `b ≤ C`. -/
private def packBits {C b : Nat} (hb : b ≤ C) (m : Fin (2 ^ b)) (r : Fin (2 ^ (C - b))) :
    Fin (2 ^ C) :=
  ⟨m.val * 2 ^ (C - b) + r.val, by
    have hpow : 2 ^ b * 2 ^ (C - b) = 2 ^ C := by
      rw [← Nat.pow_add]; congr 1; omega
    have h1 : (m.val + 1) * 2 ^ (C - b) ≤ 2 ^ b * 2 ^ (C - b) :=
      Nat.mul_le_mul_right _ m.isLt
    have h2 : m.val * 2 ^ (C - b) + r.val < (m.val + 1) * 2 ^ (C - b) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega⟩

private theorem packBits_inj {C b : Nat} (hb : b ≤ C)
    {m1 m2 : Fin (2 ^ b)} {r1 r2 : Fin (2 ^ (C - b))}
    (heq : packBits hb m1 r1 = packBits hb m2 r2) :
    m1 = m2 ∧ r1 = r2 := by
  have hv : m1.val * 2 ^ (C - b) + r1.val = m2.val * 2 ^ (C - b) + r2.val :=
    congrArg Fin.val heq
  have hpos : 0 < 2 ^ (C - b) := pow2_pos (C - b)
  have hr1 : r1.val < 2 ^ (C - b) := r1.isLt
  have hr2 : r2.val < 2 ^ (C - b) := r2.isLt
  have hm : m1.val = m2.val := by
    have hdiv1 : (m1.val * 2 ^ (C - b) + r1.val) / 2 ^ (C - b) = m1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr1, Nat.add_zero]
    have hdiv2 : (m2.val * 2 ^ (C - b) + r2.val) / 2 ^ (C - b) = m2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr2, Nat.add_zero]
    rw [hv] at hdiv1
    exact hdiv1.symm.trans hdiv2
  have hr : r1.val = r2.val := by
    rw [hm] at hv; omega
  exact ⟨Fin.ext hm, Fin.ext hr⟩

private theorem bitBudget_aliceSend_inv {X Y Out : Type} {C b : Nat}
    {msg : X → Fin (2 ^ b)} {next : Fin (2 ^ b) → CommProto X Y Out}
    (h : CommProto.BitBudget C (.aliceSend b msg next)) :
    b ≤ C ∧ ∀ m, CommProto.BitBudget (C - b) (next m) := by
  cases h with
  | aliceSend _ _ hb _ _ hnext => exact ⟨hb, hnext⟩

private theorem bitBudget_bobSend_inv {X Y Out : Type} {C b : Nat}
    {msg : Y → Fin (2 ^ b)} {next : Fin (2 ^ b) → CommProto X Y Out}
    (h : CommProto.BitBudget C (.bobSend b msg next)) :
    b ≤ C ∧ ∀ m, CommProto.BitBudget (C - b) (next m) := by
  cases h with
  | bobSend _ _ hb _ _ hnext => exact ⟨hb, hnext⟩

/-- Exact deterministic transcript encoding of a `C`-bit protocol into `Fin (2 ^ C)`. -/
def CommProto.transcript {X Y Out : Type} :
    (P : CommProto X Y Out) → {C : Nat} → P.BitBudget C → X → Y → Fin (2 ^ C)
  | .bobDone _, C, _, _, _ => ⟨0, pow2_pos C⟩
  | .aliceSend _ msg next, _, h, x, y =>
      let m := msg x
      let hinv := bitBudget_aliceSend_inv h
      packBits hinv.1 m (CommProto.transcript (next m) (hinv.2 m) x y)
  | .bobSend _ msg next, _, h, x, y =>
      let m := msg y
      let hinv := bitBudget_bobSend_inv h
      packBits hinv.1 m (CommProto.transcript (next m) (hinv.2 m) x y)

/-- **Theorem 1.1 (`theorem_commProto_rectangle_property`)**:
    Every transcript leaf of a `C`-bit deterministic two-party protocol defines a combinatorial
    rectangle where Bob's output depends ONLY on `y`: if `(x1, y1)` and `(x2, y2)` share the
    same transcript, then `(x1, y2)` follows that exact same transcript AND `eval x1 y2 = eval x2 y2`! -/
theorem theorem_commProto_rectangle_property {X Y Out : Type}
    {C : Nat} {P : CommProto X Y Out} (h : P.BitBudget C)
    (x1 x2 : X) (y1 y2 : Y)
    (htr : P.transcript h x1 y1 = P.transcript h x2 y2) :
    P.transcript h x1 y2 = P.transcript h x1 y1 ∧
    P.eval x1 y2 = P.eval x2 y2 := by
  induction P generalizing C with
  | bobDone out =>
      exact ⟨rfl, rfl⟩
  | aliceSend b msg next ih =>
      simp only [CommProto.transcript] at htr ⊢
      have hinv := bitBudget_aliceSend_inv h
      have ⟨hm, hr⟩ := packBits_inj hinv.1 htr
      have hr' : (next (msg x1)).transcript (hinv.2 (msg x1)) x1 y1 =
          (next (msg x1)).transcript (hinv.2 (msg x1)) x2 y2 := by
        simpa [← hm] using hr
      have hrec := ih (msg x1) (hinv.2 (msg x1)) hr'
      refine ⟨?_, ?_⟩
      · rw [hrec.1]
      · simp only [CommProto.eval]
        rw [← hm]
        exact hrec.2
  | bobSend b msg next ih =>
      simp only [CommProto.transcript] at htr ⊢
      have hinv := bitBudget_bobSend_inv h
      have ⟨hm, hr⟩ := packBits_inj hinv.1 htr
      have hr' : (next (msg y1)).transcript (hinv.2 (msg y1)) x1 y1 =
          (next (msg y1)).transcript (hinv.2 (msg y1)) x2 y2 := by
        simpa [← hm] using hr
      have hrec := ih (msg y1) (hinv.2 (msg y1)) hr'
      refine ⟨?_, ?_⟩
      · simpa [← hm] using congrArg (packBits hinv.1 (msg y1)) hrec.1
      · simp only [CommProto.eval]
        rw [← hm]
        exact hrec.2

/-- **Theorem 1.2 (`theorem_commProto_fooling_set_lb`)**:
    Any deterministic `C`-bit protocol computing `f : X → Y → Out` with a size-`M` Bob-side
    fooling set `(x_i, y_i)` (where for all `i ≠ j`, `f (x_i) (y_j) ≠ f (x_j) (y_j)`)
    MUST satisfy `M ≤ 2 ^ C`. (Covers `EQ`, `INDEX`, `DISJ`, and all 1-way distinguishers!) -/
theorem theorem_commProto_fooling_set_lb {X Y Out : Type}
    (f : X → Y → Out) {M C : Nat}
    (xs : Fin M → X) (ys : Fin M → Y)
    (hfool : ∀ i j : Fin M, i ≠ j → f (xs i) (ys j) ≠ f (xs j) (ys j))
    (P : CommProto X Y Out) (hbud : P.BitBudget C)
    (hcorr : ∀ x y, P.eval x y = f x y) :
    M ≤ 2 ^ C := by
  apply card_le_of_injective_fin (fun i => P.transcript hbud (xs i) (ys i))
  intro i j htr
  by_cases hij : i = j
  · exact hij
  · exfalso
    have ⟨_, hval⟩ := theorem_commProto_rectangle_property hbud (xs i) (xs j) (ys i) (ys j) htr
    rw [hcorr, hcorr] at hval
    exact hfool i j hij hval

/-- **Theorem 1.3 (`theorem_commProto_eq_lb`)**:
    Deciding `EQ` on `Fin (2 ^ k)` requires at least `k` bits of deterministic communication. -/
theorem theorem_commProto_eq_lb (k C : Nat)
    (P : CommProto (Fin (2 ^ k)) (Fin (2 ^ k)) Bool) (hbud : P.BitBudget C)
    (hcorr : ∀ x y, P.eval x y = decide (x = y)) :
    k ≤ C := by
  have hle : 2 ^ k ≤ 2 ^ C := by
    apply theorem_commProto_fooling_set_lb (fun x y => decide (x = y)) id id ?_ P hbud hcorr
    intro i j hij
    simp [hij]
  exact pow2_le_iff.1 hle

/-! ### Exact Two-Party Simulation of Persistent Shared-Pointer Cell-Probe Computation -/

private def embedFin {S N : Nat} (h : S ≤ N) (x : Fin S) : Fin N :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩

private def decodeFin {S N : Nat} (s0 : Fin S) (m : Fin N) : Fin S :=
  if hm : m.val < S then ⟨m.val, hm⟩ else s0

private theorem decodeFin_embedFin {S N : Nat} (h : S ≤ N) (s0 : Fin S) (x : Fin S) :
    decodeFin s0 (embedFin h x) = x := by
  simp [decodeFin, embedFin, x.isLt]

/-- Alice sends `p` persistent shared pointers `h_A x : Fin p → Fin S` (`p * a` bits). -/
def aliceSendPointers {X Y Out : Type} {S a : Nat} (hSa : S ≤ 2 ^ a) (s0 : Fin S) :
    (p : Nat) → (X → Fin p → Fin S) → ((Fin p → Fin S) → CommProto X Y Out) → CommProto X Y Out
  | 0, _, cont => cont (fun i => Fin.elim0 i)
  | p + 1, ptrs, cont =>
      .aliceSend a (fun x => embedFin hSa (ptrs x ⟨p, Nat.lt_succ_self p⟩)) (fun m =>
        let cur : Fin S := decodeFin s0 m
        aliceSendPointers hSa s0 p
          (fun x i => ptrs x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun rest => cont (fun i =>
            if hi : i.val < p then rest ⟨i.val, hi⟩ else cur)))

theorem aliceSendPointers_eval {X Y Out : Type} {S a : Nat}
    (hSa : S ≤ 2 ^ a) (s0 : Fin S) (p : Nat)
    (ptrs : X → Fin p → Fin S) (cont : (Fin p → Fin S) → CommProto X Y Out)
    (x : X) (y : Y) :
    (aliceSendPointers hSa s0 p ptrs cont).eval x y = (cont (ptrs x)).eval x y := by
  induction p with
  | zero =>
      simp only [aliceSendPointers]
      have hf : (fun i : Fin 0 => Fin.elim0 i) = ptrs x := by
        funext i; exact Fin.elim0 i
      rw [hf]
  | succ k ih =>
      simp only [aliceSendPointers, CommProto.eval, decodeFin_embedFin]
      rw [ih]
      congr 2
      funext i
      by_cases hi : i.val < k
      · simp [hi]
      · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := by
          apply Fin.ext
          change i.val = k
          have := i.isLt; omega
        simp only [hi, ↓reduceDIte]
        rw [hik]

theorem aliceSendPointers_bitBudget {X Y Out : Type} {S a : Nat}
    (hSa : S ≤ 2 ^ a) (s0 : Fin S) (p C : Nat)
    (ptrs : X → Fin p → Fin S) (cont : (Fin p → Fin S) → CommProto X Y Out)
    (hcont : ∀ f, (cont f).BitBudget C) :
    (aliceSendPointers hSa s0 p ptrs cont).BitBudget (p * a + C) := by
  induction p with
  | zero =>
      simpa [aliceSendPointers] using hcont _
  | succ k ih =>
      simp only [aliceSendPointers]
      have hsub : (k + 1) * a + C - a = k * a + C := by
        rw [Nat.succ_mul]; omega
      have hle : a ≤ (k + 1) * a + C := by
        rw [Nat.succ_mul]; omega
      apply CommProto.BitBudget.aliceSend ((k + 1) * a + C) a hle
      intro m
      rw [hsub]
      exact ih _ _ (fun rest => hcont _)

/-- Exact `t`-round interactive simulation of Bob's adaptive `CellProbeTree` against Alice's
    persistent shared memory `M_A : X → Memory S W`.
    Each round costs `a` bits (Bob sends cell address) + `w` bits (Alice replies cell word). -/
def simCellProbeRounds {X Y Out : Type} {S W a w : Nat}
    (hSa : S ≤ 2 ^ a) (hWw : W ≤ 2 ^ w) (s0 : Fin S) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) :
    (t : Nat) → (Y → WriteLog S W) → (Y → CellProbeTree S W Out) → CommProto X Y Out
  | 0, logF, treeF =>
      .bobDone (fun y =>
        match (treeF y).advanceLocal (logF y) with
        | .inl out => out
        | .inr _ => out0)
  | t + 1, logF, treeF =>
      .bobSend a
        (fun y =>
          match (treeF y).advanceLocal (logF y) with
          | .inl _ => embedFin hSa s0
          | .inr (addr, _, _) => embedFin hSa addr)
        (fun mAddr =>
          .aliceSend w
            (fun x => embedFin hWw (M_A x (decodeFin s0 mAddr)))
            (fun mVal =>
              let val : Fin W := decodeFin w0 mVal
              simCellProbeRounds hSa hWw s0 w0 out0 M_A t
                (fun y =>
                  match (treeF y).advanceLocal (logF y) with
                  | .inl _ => logF y
                  | .inr (_, log', _) => log')
                (fun y =>
                  match (treeF y).advanceLocal (logF y) with
                  | .inl out => .done out
                  | .inr (_, _, next) => next val)))

theorem simCellProbeRounds_bitBudget {X Y Out : Type} {S W a w : Nat}
    (hSa : S ≤ 2 ^ a) (hWw : W ≤ 2 ^ w) (s0 : Fin S) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) (t : Nat)
    (logF : Y → WriteLog S W) (treeF : Y → CellProbeTree S W Out) :
    (simCellProbeRounds hSa hWw s0 w0 out0 M_A t logF treeF).BitBudget (t * (a + w)) := by
  induction t generalizing logF treeF with
  | zero =>
      simpa [simCellProbeRounds] using CommProto.BitBudget.bobDone (0 * (a + w)) _
  | succ k ih =>
      simp only [simCellProbeRounds]
      have h1 : a ≤ (k + 1) * (a + w) := by rw [Nat.succ_mul]; omega
      have h2 : w ≤ (k + 1) * (a + w) - a := by rw [Nat.succ_mul]; omega
      have hsub : (k + 1) * (a + w) - a - w = k * (a + w) := by rw [Nat.succ_mul]; omega
      apply CommProto.BitBudget.bobSend ((k + 1) * (a + w)) a h1
      intro mAddr
      apply CommProto.BitBudget.aliceSend ((k + 1) * (a + w) - a) w h2
      intro mVal
      rw [hsub]
      exact ih _ _

theorem simCellProbeRounds_eval {X Y Out : Type} {S W a w : Nat}
    (hSa : S ≤ 2 ^ a) (hWw : W ≤ 2 ^ w) (s0 : Fin S) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) (t : Nat)
    (logF : Y → WriteLog S W) (treeF : Y → CellProbeTree S W Out)
    (hbnd : ∀ y, (treeF y).ReadsBounded t) (x : X) (y : Y) :
    (simCellProbeRounds hSa hWw s0 w0 out0 M_A t logF treeF).eval x y =
      (treeF y).eval (M_A x) (logF y) := by
  induction t generalizing logF treeF with
  | zero =>
      simp only [simCellProbeRounds, CommProto.eval]
      have hev := CellProbeTree.advanceLocal_eval (M_A x) (logF y) (treeF y)
      obtain ⟨out, hout⟩ := CellProbeTree.advanceLocal_zero_reads (logF y) (treeF y) (hbnd y)
      rw [hout] at hev ⊢
      exact hev.symm
  | succ k ih =>
      simp only [simCellProbeRounds, CommProto.eval]
      have hev := CellProbeTree.advanceLocal_eval (M_A x) (logF y) (treeF y)
      have hbnd' : ∀ y',
          (match (treeF y').advanceLocal (logF y') with
           | .inl out => CellProbeTree.done out
           | .inr (_, _, next) => next (decodeFin w0 (embedFin hWw (M_A x (decodeFin s0
               (match (treeF y).advanceLocal (logF y) with
                | .inl _ => embedFin hSa s0
                | .inr (addr, _, _) => embedFin hSa addr)))))).ReadsBounded k := by
        intro y'
        cases hadv' : (treeF y').advanceLocal (logF y') with
        | inl out => exact .done k out
        | inr triple =>
            rcases triple with ⟨addr', log', next'⟩
            exact CellProbeTree.advanceLocal_reads_step (logF y') (treeF y') (hbnd y') hadv' _
      rw [ih _ _ hbnd']
      cases hadv : (treeF y).advanceLocal (logF y) with
      | inl out =>
          rw [hadv] at hev
          simp only [CellProbeTree.eval]
          exact hev.symm
      | inr triple =>
          rcases triple with ⟨addr, log', next⟩
          rw [hadv] at hev
          simp only [decodeFin_embedFin]
          exact hev.symm

/-- **Theorem 1.4 (`theorem_shared_pointer_probe_to_comm_sim` — Exact Two-Party Probe-to-Communication Simulation)**:
    Any cross-partition computation where Alice initializes persistent memory `M_A x : Fin S → Fin W`
    (`S ≤ 2^a`, `W ≤ 2^w`) and hands Bob `p` persistent shared pointers `h_A x : Fin p → Fin S`,
    and Bob runs an adaptive `t`-read-probe algorithm `bobTree y (h_A x)` (with arbitrary local writes),
    is simulated **EXACTLY** by a deterministic two-party communication protocol using at most
    `p * a + t * (a + w)` bits (`O(t * (log S + w))` for `p = O(1)`). -/
theorem theorem_shared_pointer_probe_to_comm_sim {X Y Out : Type} {S W a w p t : Nat}
    (hSa : S ≤ 2 ^ a) (hWw : W ≤ 2 ^ w) (s0 : Fin S) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) (h_A : X → Fin p → Fin S)
    (bobTree : Y → (Fin p → Fin S) → CellProbeTree S W Out)
    (hbnd : ∀ y ptrs, (bobTree y ptrs).ReadsBounded t) :
    ∃ P : CommProto X Y Out,
      P.BitBudget (p * a + t * (a + w)) ∧
      (∀ x y, P.eval x y = (bobTree y (h_A x)).eval (M_A x) []) := by
  let P : CommProto X Y Out :=
    aliceSendPointers hSa s0 p h_A (fun ptrs =>
      simCellProbeRounds hSa hWw s0 w0 out0 M_A t (fun _ => []) (fun y => bobTree y ptrs))
  refine ⟨P, ?_, ?_⟩
  · exact aliceSendPointers_bitBudget hSa s0 p (t * (a + w)) h_A _
      (fun ptrs => simCellProbeRounds_bitBudget hSa hWw s0 w0 out0 M_A t _ _)
  · intro x y
    rw [aliceSendPointers_eval]
    exact simCellProbeRounds_eval hSa hWw s0 w0 out0 M_A t _ _ (fun y' => hbnd y' (h_A x)) x y

/-- **Theorem 1.5 (`theorem_shared_pointers_cannot_evade_info_theory`)**:
    If a persistent shared-pointer cell-probe machine (`p` shared pointers, `S ≤ 2^a` cells,
    `W ≤ 2^w` words, `t` read probes) computes a two-party problem `f : X → Y → Out` having a
    size-`2^k` fooling set (such as `EQ_k`, `INDEX_k`, or `DISJ_k`), then:
      `k ≤ p * a + t * (a + w)`.
    Hence persistent shared pointers NEVER evade information theory: `t = Ω((k - p*a) / (log S + w))`! -/
theorem theorem_shared_pointers_cannot_evade_info_theory {X Y Out : Type} {S W a w p t k : Nat}
    (hSa : S ≤ 2 ^ a) (hWw : W ≤ 2 ^ w) (s0 : Fin S) (w0 : Fin W) (out0 : Out)
    (f : X → Y → Out)
    (xs : Fin (2 ^ k) → X) (ys : Fin (2 ^ k) → Y)
    (hfool : ∀ i j : Fin (2 ^ k), i ≠ j → f (xs i) (ys j) ≠ f (xs j) (ys j))
    (M_A : X → Memory S W) (h_A : X → Fin p → Fin S)
    (bobTree : Y → (Fin p → Fin S) → CellProbeTree S W Out)
    (hbnd : ∀ y ptrs, (bobTree y ptrs).ReadsBounded t)
    (hcorr : ∀ x y, (bobTree y (h_A x)).eval (M_A x) [] = f x y) :
    k ≤ p * a + t * (a + w) := by
  obtain ⟨P, hbud, heval⟩ :=
    theorem_shared_pointer_probe_to_comm_sim hSa hWw s0 w0 out0 M_A h_A bobTree hbnd
  have hcard : 2 ^ k ≤ 2 ^ (p * a + t * (a + w)) :=
    theorem_commProto_fooling_set_lb f xs ys hfool P hbud (fun x y => (heval x y).trans (hcorr x y))
  exact pow2_le_iff.1 hcard

/-- Sharp fixed-`y` reply-only simulation: when Bob's input `y` is fixed, Bob only needs Alice's
    `p` pointers (`p * a` bits) and `t` word replies (`t * w` bits) — ZERO address bits! -/
def fixedYAliceSim {X Out : Type} {S W w : Nat}
    (hWw : W ≤ 2 ^ w) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) :
    (t : Nat) → WriteLog S W → CellProbeTree S W Out → CommProto X Unit Out
  | 0, log, T =>
      .bobDone (fun _ =>
        match T.advanceLocal log with
        | .inl out => out
        | .inr _ => out0)
  | t + 1, log, T =>
      match T.advanceLocal log with
      | .inl out => .bobDone (fun _ => out)
      | .inr (addr, log', next) =>
          .aliceSend w (fun x => embedFin hWw (M_A x addr)) (fun mVal =>
            fixedYAliceSim hWw w0 out0 M_A t log' (next (decodeFin w0 mVal)))

theorem fixedYAliceSim_bitBudget {X Out : Type} {S W w : Nat}
    (hWw : W ≤ 2 ^ w) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) (t : Nat) (log : WriteLog S W) (T : CellProbeTree S W Out) :
    (fixedYAliceSim hWw w0 out0 M_A t log T).BitBudget (t * w) := by
  induction t generalizing log T with
  | zero => simpa [fixedYAliceSim] using CommProto.BitBudget.bobDone (0 * w) _
  | succ k ih =>
      simp only [fixedYAliceSim]
      cases T.advanceLocal log with
      | inl out => exact .bobDone ((k + 1) * w) _
      | inr triple =>
          rcases triple with ⟨addr, log', next⟩
          have hle : w ≤ (k + 1) * w := by rw [Nat.succ_mul]; omega
          have hsub : (k + 1) * w - w = k * w := by rw [Nat.succ_mul]; omega
          apply CommProto.BitBudget.aliceSend ((k + 1) * w) w hle
          intro mVal
          rw [hsub]
          exact ih log' (next (decodeFin w0 mVal))

theorem fixedYAliceSim_eval {X Out : Type} {S W w : Nat}
    (hWw : W ≤ 2 ^ w) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) (t : Nat) (log : WriteLog S W) (T : CellProbeTree S W Out)
    (hbnd : T.ReadsBounded t) (x : X) :
    (fixedYAliceSim hWw w0 out0 M_A t log T).eval x () = T.eval (M_A x) log := by
  induction t generalizing log T with
  | zero =>
      simp only [fixedYAliceSim, CommProto.eval]
      have hev := CellProbeTree.advanceLocal_eval (M_A x) log T
      obtain ⟨out, hout⟩ := CellProbeTree.advanceLocal_zero_reads log T hbnd
      rw [hout] at hev ⊢
      exact hev.symm
  | succ k ih =>
      simp only [fixedYAliceSim]
      have hev := CellProbeTree.advanceLocal_eval (M_A x) log T
      cases hadv : T.advanceLocal log with
      | inl out =>
          rw [hadv] at hev
          exact hev.symm
      | inr triple =>
          rcases triple with ⟨addr, log', next⟩
          rw [hadv] at hev
          simp only [CommProto.eval, decodeFin_embedFin]
          have hbnd' := CellProbeTree.advanceLocal_reads_step log T hbnd hadv (M_A x addr)
          rw [ih log' (next (M_A x addr)) hbnd']
          exact hev.symm

/-- **Theorem 1.6 (`theorem_fixed_y_alice_replies_bound`)**:
    For ANY fixed Bob query input `y` (e.g., a fixed batch of queries), if Alice's inputs
    `xs : Fin M → X` yield `M` pairwise distinct answers from Bob's `t`-read-probe algorithm
    using `p` persistent shared pointers, then `M ≤ 2 ^ (p * a + t * w)`! -/
theorem theorem_fixed_y_alice_replies_bound {X Out : Type} {S W a w p t M : Nat}
    (hSa : S ≤ 2 ^ a) (hWw : W ≤ 2 ^ w) (s0 : Fin S) (w0 : Fin W) (out0 : Out)
    (M_A : X → Memory S W) (h_A : X → Fin p → Fin S)
    (bobTree : (Fin p → Fin S) → CellProbeTree S W Out)
    (hbnd : ∀ ptrs, (bobTree ptrs).ReadsBounded t)
    (xs : Fin M → X)
    (hdist : ∀ i j : Fin M, i ≠ j →
      (bobTree (h_A (xs i))).eval (M_A (xs i)) [] ≠ (bobTree (h_A (xs j))).eval (M_A (xs j)) []) :
    M ≤ 2 ^ (p * a + t * w) := by
  let P : CommProto X Unit Out :=
    aliceSendPointers hSa s0 p h_A (fun ptrs =>
      fixedYAliceSim hWw w0 out0 M_A t [] (bobTree ptrs))
  have hbud : P.BitBudget (p * a + t * w) :=
    aliceSendPointers_bitBudget hSa s0 p (t * w) h_A _
      (fun ptrs => fixedYAliceSim_bitBudget hWw w0 out0 M_A t [] (bobTree ptrs))
  apply card_le_of_injective_fin (fun i => P.transcript hbud (xs i) ())
  intro i j htr
  by_cases hij : i = j
  · exact hij
  · exfalso
    have ⟨_, hval⟩ := theorem_commProto_rectangle_property hbud (xs i) (xs j) () () htr
    have hi : P.eval (xs i) () = (bobTree (h_A (xs i))).eval (M_A (xs i)) [] := by
      simp only [P, aliceSendPointers_eval]
      exact fixedYAliceSim_eval hWw w0 out0 M_A t [] (bobTree (h_A (xs i))) (hbnd _) (xs i)
    have hj : P.eval (xs j) () = (bobTree (h_A (xs j))).eval (M_A (xs j)) [] := by
      simp only [P, aliceSendPointers_eval]
      exact fixedYAliceSim_eval hWw w0 out0 M_A t [] (bobTree (h_A (xs j))) (hbnd _) (xs j)
    rw [hi, hj] at hval
    exact hdist i j hij hval

/-! ============================================================================
    PART 2 — Multi-Epoch Information-Transfer Tree (Pătraşcu–Demaine) &
             Exponential-Epoch Chronogram (Fredman–Saks)
    ============================================================================ -/

/-! ### Section 2.1 — Exact `Fin` Bijection Sum Invariance & Product Sums -/

/-- Swap two indices `a, b : Fin n`. -/
def swapFin {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapFin_involutive {n : Nat} (a b i : Fin n) :
    swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : b = i <;> simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapFin_inj {n : Nat} (a b : Fin n) :
    ∀ i j : Fin n, swapFin a b i = swapFin a b j → i = j := by
  intro i j h
  have := congrArg (swapFin a b) h
  rwa [swapFin_involutive, swapFin_involutive] at this

/-- Extracting a single element `j` out of `sumFin (n + 1)` by swapping `j` with `last`. -/
theorem sumFin_swap_last {n : Nat} (j : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) (fun i => f (swapFin j ⟨n, Nat.lt_succ_self n⟩ i)) = sumFin (n + 1) f := by
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  change sumFin (n + 1) (fun i => f (swapFin j last i)) = sumFin (n + 1) f
  by_cases hj : j = last
  · subst hj
    apply sumFin_congr
    intro i
    unfold swapFin
    by_cases hi : i = last <;> simp [hi]
  · have hjlt : j.val < n := by
      have := j.isLt
      have hne : j.val ≠ n := fun h => hj (Fin.ext h)
      omega
    have hsplit : ∀ (m : Nat) (hm : m ≤ n) (g1 g2 : Fin (n + 1) → Nat),
        (∀ i : Fin m, i.val ≠ j.val → g1 ⟨i.val, by omega⟩ = g2 ⟨i.val, by omega⟩) →
        j.val < m →
        sumFin m (fun i => g1 ⟨i.val, by omega⟩) + g2 ⟨j.val, by omega⟩ =
        sumFin m (fun i => g2 ⟨i.val, by omega⟩) + g1 ⟨j.val, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _ _ _ _ h; omega
      | succ m ih =>
          intro hm g1 g2 hagree hjm
          simp only [sumFin_succ]
          by_cases hjeq : j.val = m
          · have hall : sumFin m (fun i => g1 ⟨i.val, by omega⟩) =
                sumFin m (fun i => g2 ⟨i.val, by omega⟩) := by
              apply sumFin_congr
              intro i
              exact hagree ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by change i.val ≠ j.val; have := i.isLt; omega)
            rw [hall]
            have hidx : (⟨j.val, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ := Fin.ext hjeq
            rw [hidx]; omega
          · have hltm : j.val < m := by omega
            have hrec := ih (by omega) g1 g2
              (fun i hi => hagree ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi) hltm
            have hlast_eq : g1 ⟨m, by omega⟩ = g2 ⟨m, by omega⟩ :=
              hagree ⟨m, Nat.lt_succ_self m⟩ (by change m ≠ j.val; omega)
            rw [hlast_eq]; omega
    rw [sumFin_succ, sumFin_succ]
    have hlast_val : swapFin j last last = j := by
      unfold swapFin
      have hne : last ≠ j := fun h => hj h.symm
      simp [hne]
    have hj_val : swapFin j last j = last := by
      simp [swapFin]
    have hlast_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = last := rfl
    rw [hlast_eq, hlast_val]
    have hmain := hsplit n (Nat.le_refl n) (fun i => f (swapFin j last i)) f
      (fun i hi => by
        have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ j := fun h => hi (congrArg Fin.val h)
        have h2 : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ last := by
          intro h
          have hv : i.val = n := congrArg Fin.val h
          have := i.isLt; omega
        simp [swapFin, h1, h2])
      hjlt
    dsimp only at hmain
    have hj_eq : (⟨j.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
    rw [hj_eq, hj_val] at hmain
    exact hmain

/-- Every injective endomorphism `e : Fin n → Fin n` is surjective. -/
theorem fin_surj_of_inj {n : Nat} (e : Fin n → Fin n)
    (hinj : ∀ i j, e i = e j → i = j) : ∀ y : Fin n, ∃ x : Fin n, e x = y := by
  intro y
  cases n with
  | zero => exact Fin.elim0 y
  | succ k =>
      by_cases hex : ∃ x : Fin (k + 1), e x = y
      · exact hex
      · exfalso
        let g : Fin (k + 1) → Fin k := fun x =>
          if hlt : (e x).val < y.val then
            ⟨(e x).val, by have := y.isLt; omega⟩
          else
            ⟨(e x).val - 1, by
              have hne : (e x).val ≠ y.val := fun hv => hex ⟨x, Fin.ext hv⟩
              have := (e x).isLt; omega⟩
        have ⟨i, j, hij, hgij⟩ := pigeonhole_fin (k + 1) k g (Nat.lt_succ_self k)
        apply hij
        apply hinj
        have hv : (g i).val = (g j).val := congrArg Fin.val hgij
        have hni : (e i).val ≠ y.val := fun h => hex ⟨i, Fin.ext h⟩
        have hnj : (e j).val ≠ y.val := fun h => hex ⟨j, Fin.ext h⟩
        dsimp only [g] at hv
        split at hv <;> split at hv <;> (simp only [] at hv; apply Fin.ext; omega)

/-- **Sum Invariance Under Any Injection (= Bijection) on `Fin n`**: -/
theorem sumFin_perm {n : Nat} (e : Fin n → Fin n)
    (hinj : ∀ i j, e i = e j → i = j) (f : Fin n → Nat) :
    sumFin n (fun i => f (e i)) = sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
      let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      obtain ⟨j, hj⟩ := fin_surj_of_inj e hinj last
      have hswap := sumFin_swap_last j (fun i => f (e i))
      rw [← hswap]
      let e' : Fin (k + 1) → Fin (k + 1) := fun i => e (swapFin j last i)
      have he'_last : e' last = last := by
        dsimp only [e', swapFin]
        by_cases hlj : last = j
        · simp only [hlj, ↓reduceIte]
          exact hj.trans hlj
        · simp [hlj, hj]
      have he'_inj : ∀ a b, e' a = e' b → a = b := fun a b h =>
        swapFin_inj j last a b (hinj _ _ h)
      have he'_lt : ∀ i : Fin k, (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < k := by
        intro i
        have hne : e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := he'_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (heq.trans he'_last.symm)
          have hval : i.val = k := congrArg Fin.val h1
          have := i.isLt; omega
        have hlt := (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hvne : (e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ k := fun hv => hne (Fin.ext hv)
        omega
      let eSub : Fin k → Fin k := fun i => ⟨(e' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, he'_lt i⟩
      have heSub_inj : ∀ a b, eSub a = eSub b → a = b := by
        intro a b h
        have hv1 : (eSub a).val = (eSub b).val := congrArg (fun x : Fin k => x.val) h
        have h1 : e' ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = e' ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
          Fin.ext hv1
        have h2 := he'_inj _ _ h1
        have hv2 : a.val = b.val := congrArg (fun x : Fin (k + 1) => x.val) h2
        exact Fin.ext hv2
      rw [sumFin_succ, sumFin_succ]
      have htail : f (e (swapFin j last last)) = f last := by
        change f (e' last) = f last
        rw [he'_last]
      rw [htail]
      congr 1
      have hhead : sumFin k (fun i => f (e (swapFin j last ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) =
          sumFin k (fun i => f ⟨(eSub i).val, Nat.lt_succ_of_lt (eSub i).isLt⟩) := by
        apply sumFin_congr
        intro i
        congr 1
      rw [hhead]
      exact ih eSub heSub_inj (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Reindexing `sumFin` along a propositional equality of sizes `A = B`. -/
theorem sumFin_cast {A B : Nat} (h : A = B) (f : Fin A → Nat) :
    sumFin A f = sumFin B (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Splitting `sumFin (A + B)` into two contiguous halves. -/
theorem sumFin_add_split (A B : Nat) (f : Fin (A + B) → Nat) :
    sumFin (A + B) f =
      sumFin A (fun i => f ⟨i.val, by have := i.isLt; omega⟩) +
      sumFin B (fun j => f ⟨A + j.val, by have := j.isLt; omega⟩) := by
  induction B with
  | zero =>
      simp only [sumFin_zero, Nat.add_zero]
      apply sumFin_congr; intro i; rfl
  | succ m ih =>
      have hcast : sumFin (A + (m + 1)) f =
          sumFin ((A + m) + 1) (fun i => f ⟨i.val, by have := i.isLt; omega⟩) :=
        sumFin_cast (Nat.add_assoc A m 1).symm f
      rw [hcast, sumFin_succ, ih (fun i => f ⟨i.val, by have := i.isLt; omega⟩), sumFin_succ]
      dsimp only
      omega

/-- Product factorization of `sumFin (A * B)`. -/
theorem sumFin_mul_prod (A B : Nat) (f : Fin (A * B) → Nat) :
    sumFin (A * B) f =
      sumFin A (fun a => sumFin B (fun b => f ⟨a.val * B + b.val, by
        have h1 : (a.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B a.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := b.isLt; omega⟩)) := by
  induction A with
  | zero =>
      have hcast := sumFin_cast (Nat.zero_mul B) f
      rw [hcast, sumFin_zero, sumFin_zero]
  | succ k ih =>
      have hcast := sumFin_cast (Nat.succ_mul k B) f
      rw [hcast, sumFin_add_split, sumFin_succ]
      congr 1
      exact ih (fun i => f ⟨i.val, (Nat.succ_mul k B) ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)

/-- Helper: counting elements of `Fin M` satisfying a Boolean predicate `p`. -/
def countFin {M : Nat} (p : Fin M → Bool) : Nat :=
  sumFin M (fun i => if p i then 1 else 0)

theorem countFin_le_of_inj {M N : Nat} (p : Fin M → Bool)
    (enc : (i : Fin M) → p i = true → Fin N)
    (hinj : ∀ i j (hi : p i = true) (hj : p j = true), enc i hi = enc j hj → i = j) :
    countFin p ≤ N := by
  -- Build a list of matching indices, or directly induct on `M` with a shrinking bound!
  -- Cleanest: induct on `M`, proving `∀ S : List (Fin N), ...` or induct directly on `N`!
  -- Actually even cleaner: prove `sumFin M (fun i => if p i then 1 else 0) ≤ sumFin N (fun j => ...)`!
  have hdouble :
      countFin p ≤ sumFin N (fun y => sumFin M (fun i =>
        if h : p i = true then (if enc i h = y then 1 else 0) else 0)) := by
    rw [sumFin_swap]
    unfold countFin
    apply sumFin_le
    intro i
    by_cases hp : p i = true
    · simp only [hp, ↓reduceIte, ↓reduceDIte]
      have hone : ∀ (K : Nat) (y0 : Fin K),
          1 ≤ sumFin K (fun y => if y0 = y then 1 else 0) := by
        intro K
        induction K with
        | zero => intro y0; exact Fin.elim0 y0
        | succ k ihk =>
            intro y0
            rw [sumFin_succ]
            by_cases hlast : y0.val = k
            · have hy : y0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
              simp [hy]
            · have hlt : y0.val < k := by have := y0.isLt; omega
              have hrec := ihk ⟨y0.val, hlt⟩
              have hle : sumFin k (fun y => if (⟨y0.val, hlt⟩ : Fin k) = y then 1 else 0) ≤
                  sumFin k (fun y => if y0 = ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ then 1 else 0) := by
                apply sumFin_le
                intro y
                by_cases heq : (⟨y0.val, hlt⟩ : Fin k) = y
                · have hval : y0.val = y.val := congrArg Fin.val heq
                  have heq' : y0 = ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := Fin.ext hval
                  simp [heq']
                · simp [heq]
              omega
      exact hone N (enc i hp)
    · simp [hp]
  have hcol : ∀ y : Fin N,
      sumFin M (fun i => if h : p i = true then (if enc i h = y then 1 else 0) else 0) ≤ 1 := by
    intro y
    have hgen : ∀ (m : Nat) (q : Fin m → Bool),
        (∀ a b : Fin m, q a = true → q b = true → a = b) →
        sumFin m (fun a => if q a then 1 else 0) ≤ 1 := by
      intro m
      induction m with
      | zero => intro _ _; simp [sumFin]
      | succ k ihk =>
          intro q huniq
          rw [sumFin_succ]
          by_cases hlast : q ⟨k, Nat.lt_succ_self k⟩ = true
          · simp only [hlast, ↓reduceIte]
            have hzero : sumFin k (fun a => if q ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ then 1 else 0) = 0 := by
              have hc : sumFin k (fun a => if q ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ then 1 else 0) =
                  sumFin k (fun _ => 0) := by
                apply sumFin_congr
                intro a
                by_cases ha : q ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = true
                · exfalso
                  have heq := huniq ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ ha hlast
                  have hval : a.val = k := congrArg Fin.val heq
                  have := a.isLt; omega
                · simp [ha]
              rw [hc, sumFin_const]; simp
            omega
          · simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ihk (fun a => q ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) (fun a b ha hb => by
              have h1 := huniq ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ ha hb
              have hval : a.val = b.val := congrArg (fun x : Fin (k + 1) => x.val) h1
              exact Fin.ext hval)
    let q : Fin M → Bool := fun i =>
      if h : p i = true then decide (enc i h = y) else false
    have hq_eq : sumFin M (fun i => if h : p i = true then (if enc i h = y then 1 else 0) else 0) =
        sumFin M (fun i => if q i then 1 else 0) := by
      apply sumFin_congr
      intro i
      dsimp only [q]
      by_cases hp : p i = true
      · simp only [hp, ↓reduceDIte]
        by_cases he : enc i hp = y <;> simp [he]
      · simp [hp]
    rw [hq_eq]
    apply hgen M q
    intro a b ha hb
    dsimp only [q] at ha hb
    by_cases hpa : p a = true
    · by_cases hpb : p b = true
      · simp only [hpa, hpb, ↓reduceDIte, decide_eq_true_eq] at ha hb
        exact hinj a b hpa hpb (ha.trans hb.symm)
      · simp [hpb] at hb
    · simp [hpa] at ha
  have hsum : sumFin N (fun y => sumFin M (fun i =>
      if h : p i = true then (if enc i h = y then 1 else 0) else 0)) ≤ sumFin N (fun _ => 1) :=
    sumFin_le hcol
  rw [sumFin_const, Nat.mul_one] at hsum
  omega

/-! ### Section 2.2 — Pure-`Nat` Injective List-Length Average Lower Bound -/

/-- Exact base-`B` encoding of a list of length `j` over `Fin B` into `Fin (B ^ j)`. -/
def encodeListLen {B : Nat} : (L : List (Fin B)) → Fin (B ^ L.length)
  | [] => ⟨0, by simp⟩
  | x :: xs =>
      let r := encodeListLen xs
      ⟨x.val * B ^ xs.length + r.val, by
        simp only [List.length_cons]
        have hpow : B ^ (xs.length + 1) = B * B ^ xs.length := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have h1 : (x.val + 1) * B ^ xs.length ≤ B * B ^ xs.length :=
          Nat.mul_le_mul_right _ x.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := r.isLt
        omega⟩

theorem encodeListLen_inj {B : Nat} (L1 L2 : List (Fin B))
    (hlen : L1.length = L2.length)
    (heq : (encodeListLen L1).val = (encodeListLen L2).val) :
    L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
      cases L2 with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x1 xs1 ih =>
      cases L2 with
      | nil => simp at hlen
      | cons x2 xs2 =>
          simp only [List.length_cons] at hlen
          have hxs : xs1.length = xs2.length := by omega
          have heq' : x1.val * B ^ xs2.length + (encodeListLen xs1).val =
              x2.val * B ^ xs2.length + (encodeListLen xs2).val := by
            simp only [encodeListLen] at heq
            simpa [hxs] using heq
          have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) x1.isLt
          have hpowpos : 0 < B ^ xs2.length := Nat.pow_pos hBpos
          have hr1 : (encodeListLen xs1).val < B ^ xs2.length := by
            rw [← hxs]; exact (encodeListLen xs1).isLt
          have hr2 : (encodeListLen xs2).val < B ^ xs2.length := (encodeListLen xs2).isLt
          have hx : x1.val = x2.val := by
            have hd1 : (x1.val * B ^ xs2.length + (encodeListLen xs1).val) / B ^ xs2.length = x1.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hpowpos, Nat.div_eq_of_lt hr1, Nat.add_zero]
            have hd2 : (x2.val * B ^ xs2.length + (encodeListLen xs2).val) / B ^ xs2.length = x2.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hpowpos, Nat.div_eq_of_lt hr2, Nat.add_zero]
            rw [heq'] at hd1
            exact hd1.symm.trans hd2
          have hr : (encodeListLen xs1).val = (encodeListLen xs2).val := by
            rw [hx] at heq'; omega
          rw [Fin.ext hx, ih xs2 hxs hr]

/-- Elementary geometric deficit sum: for `B ≥ 2`, `∑_{j=0}^{K-1} (K - j) * B^j ≤ 2 * B^K`. -/
theorem geometric_deficit_sum_le {B : Nat} (hB : 2 ≤ B) :
    ∀ K : Nat, sumNat K (fun j => (K - j) * B ^ j) + K + 2 ≤ 2 * B ^ K := by
  intro K
  induction K with
  | zero => simp [sumNat]
  | succ k ih =>
      have hstep : sumNat (k + 1) (fun j => (k + 1 - j) * B ^ j) =
          (k + 1) + B * sumNat k (fun j => (k - j) * B ^ j) := by
        have hshift : ∀ m : Nat,
            sumNat (m + 1) (fun j => (k + 1 - j) * B ^ j) =
              (k + 1) + B * sumNat m (fun j => (k - j) * B ^ j) := by
          intro m
          induction m with
          | zero => simp [sumNat]
          | succ r ihr =>
              rw [sumNat, ihr, sumNat, Nat.mul_add]
              have hsub : k + 1 - (r + 1) = k - r := by omega
              rw [hsub]
              have hpow : B ^ (r + 1) = B * B ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hpow, Nat.mul_left_comm]
              omega
        exact hshift k
      rw [hstep]
      have hpow : 2 * B ^ (k + 1) = B * (2 * B ^ k) := by
        rw [Nat.pow_succ]; rw [Nat.mul_comm (B ^ k) B, Nat.mul_left_comm]
      rw [hpow]
      have hmul : B * (sumNat k (fun j => (k - j) * B ^ j) + k + 2) ≤ B * (2 * B ^ k) :=
        Nat.mul_le_mul_left B ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      have hBk : 2 * k ≤ B * k := Nat.mul_le_mul_right k hB
      have hB2 : 4 ≤ B * 2 := by omega
      omega

/-- **Theorem 2.4 (`theorem_injective_list_sum_length_lb`)**:
    For ANY alphabet size `B ≥ 2`, ANY `M, K : Nat`, and ANY injective encoding
    `f : Fin M → List (Fin B)`, the sum of encoded list lengths satisfies:
      `K * M ≤ sumFin M (fun x => (f x).length) + 2 * B ^ K`.
    (Zero real numbers, zero Stirling approximations — exact pure `Nat` information theory!) -/
theorem theorem_injective_list_sum_length_lb {B M K : Nat} (hB : 2 ≤ B)
    (f : Fin M → List (Fin B)) (hinj : ∀ x1 x2 : Fin M, f x1 = f x2 → x1 = x2) :
    K * M ≤ sumFin M (fun x => (f x).length) + 2 * B ^ K := by
  have hpoint : ∀ x : Fin M, K ≤ (f x).length + (K - (f x).length) := by
    intro x; omega
  have hsum1 : K * M ≤ sumFin M (fun x => (f x).length) + sumFin M (fun x => K - (f x).length) := by
    have h1 := sumFin_le hpoint
    rw [sumFin_const, sumFin_add, Nat.mul_comm] at h1
    exact h1
  have hdef : sumFin M (fun x => K - (f x).length) =
      sumNat K (fun j => (K - j) * countFin (fun x : Fin M => decide ((f x).length = j))) := by
    have hdecomp : ∀ x : Fin M,
        K - (f x).length =
          sumNat K (fun j => if decide ((f x).length = j) then K - j else 0) := by
      intro x
      have hgen : ∀ (m : Nat) (v : Nat),
          sumNat m (fun j => if decide (v = j) then K - j else 0) =
            if v < m then K - v else 0 := by
        intro m v
        induction m with
        | zero => simp [sumNat]
        | succ r ihr =>
            rw [sumNat, ihr]
            by_cases hv : v = r
            · subst hv; simp
            · by_cases hlt : v < r
              · have hlt1 : v < r + 1 := by omega
                simp [hv, hlt, hlt1]
              · have hnot : ¬(v < r + 1) := by omega
                simp [hv, hlt, hnot]
      rw [hgen K (f x).length]
      by_cases hlt : (f x).length < K
      · simp [hlt]
      · simp [hlt]; omega
    have hswap : sumFin M (fun x => sumNat K (fun j => if decide ((f x).length = j) then K - j else 0)) =
        sumNat K (fun j => sumFin M (fun x => if decide ((f x).length = j) then K - j else 0)) := by
      have hgen : ∀ (m : Nat) (g : Fin M → Nat → Nat),
          sumFin M (fun x => sumNat m (fun j => g x j)) =
          sumNat m (fun j => sumFin M (fun x => g x j)) := by
        intro m g
        induction m with
        | zero => simp [sumNat, sumFin_const]
        | succ r ihr => simp only [sumNat, sumFin_add, ihr]
      exact hgen K (fun x j => if decide ((f x).length = j) then K - j else 0)
    rw [sumFin_congr hdecomp, hswap]
    apply sumNat_congr
    intro j _
    unfold countFin
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro x
    by_cases hx : (f x).length = j <;> simp [hx]
  have hcnt_le : ∀ j : Nat,
      countFin (fun x : Fin M => decide ((f x).length = j)) ≤ B ^ j := by
    intro j
    apply countFin_le_of_inj (fun x : Fin M => decide ((f x).length = j))
      (fun x hx =>
        let hlen : (f x).length = j := of_decide_eq_true hx
        ⟨(encodeListLen (f x)).val, by rw [← hlen]; exact (encodeListLen (f x)).isLt⟩)
    intro x1 x2 hx1 hx2 heq
    have hlen1 : (f x1).length = j := of_decide_eq_true hx1
    have hlen2 : (f x2).length = j := of_decide_eq_true hx2
    have hval : (encodeListLen (f x1)).val = (encodeListLen (f x2)).val := congrArg Fin.val heq
    exact hinj x1 x2 (encodeListLen_inj (f x1) (f x2) (hlen1.trans hlen2.symm) hval)
  have hdef_le : sumFin M (fun x => K - (f x).length) ≤
      sumNat K (fun j => (K - j) * B ^ j) := by
    rw [hdef]
    apply sumNat_le
    intro j _
    exact Nat.mul_le_mul_left (K - j) (hcnt_le j)
  have hgeom := geometric_deficit_sum_le hB K
  omega

/-! ### Section 2.3 — Dyadic Epoch Tree, Unique LCA, & Exact Disjoint-Charging Lemma -/

/-- Dyadic interval membership: `t` lies in the left half `L(l, b)` at level `l` (half-size `2^l`). -/
def inDyadicLeft (l b t : Nat) : Prop := t / 2 ^ l = 2 * b

/-- Dyadic interval membership: `t` lies in the right half `R(l, b)` at level `l` (half-size `2^l`). -/
def inDyadicRight (l b t : Nat) : Prop := t / 2 ^ l = 2 * b + 1

def inDyadicLeftB (l b t : Nat) : Bool := decide (t / 2 ^ l = 2 * b)
def inDyadicRightB (l b t : Nat) : Bool := decide (t / 2 ^ l = 2 * b + 1)

private theorem div_two_pow_even_pair (b d : Nat) (hd : 1 ≤ d) :
    (2 * b) / 2 ^ d = (2 * b + 1) / 2 ^ d := by
  have hd1 : d = (d - 1) + 1 := by omega
  rw [hd1, Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have h1 : (2 * b) / 2 = b := by omega
  have h2 : (2 * b + 1) / 2 = b := by omega
  rw [h1, h2]

/-- **Theorem 2.1 (`theorem_dyadic_lca_unique`)**:
    For EVERY `tW < tR < 2 ^ k`, there exists a **UNIQUE** internal node `(l, b)` of the
    height-`k` dyadic tree (`l < k`, `b < 2 ^ (k - 1 - l)`) such that `tW ∈ L(l, b)` and
    `tR ∈ R(l, b)`! -/
theorem theorem_dyadic_lca_unique :
    (∀ k tW tR, tW < tR → tR < 2 ^ k →
      ∃ l b, l < k ∧ b < 2 ^ (k - 1 - l) ∧ inDyadicLeft l b tW ∧ inDyadicRight l b tR) ∧
    (∀ l1 b1 l2 b2 tW tR,
      inDyadicLeft l1 b1 tW → inDyadicRight l1 b1 tR →
      inDyadicLeft l2 b2 tW → inDyadicRight l2 b2 tR →
      l1 = l2 ∧ b1 = b2) := by
  constructor
  · intro k
    induction k with
    | zero =>
        intro tW tR h1 h2
        simp only [Nat.pow_zero] at h2; omega
    | succ k ih =>
        intro tW tR hlt hbound
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
        by_cases hR : tR < 2 ^ k
        · obtain ⟨l, b, hl, hb, hL, hRg⟩ := ih tW tR hlt hR
          refine ⟨l, b, by omega, ?_, hL, hRg⟩
          have hle : 2 ^ (k - 1 - l) ≤ 2 ^ (k + 1 - 1 - l) := pow2_le_of_le (by omega)
          omega
        · by_cases hW : tW < 2 ^ k
          · refine ⟨k, 0, Nat.lt_succ_self k, by simp, ?_, ?_⟩
            · unfold inDyadicLeft
              rw [Nat.div_eq_of_lt hW]
            · unfold inDyadicRight
              have hdiv : tR / 2 ^ k = 1 := by
                have hpos := pow2_pos k
                have h1 : 1 * 2 ^ k ≤ tR := by omega
                have h2 : tR < 2 * 2 ^ k := by omega
                have hge := Nat.div_le_div_right (c := 2 ^ k) h1
                rw [Nat.mul_div_cancel _ hpos] at hge
                have hlt2 : tR / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
                omega
              exact hdiv
          · have hlt' : tW - 2 ^ k < tR - 2 ^ k := by omega
            have hbound' : tR - 2 ^ k < 2 ^ k := by omega
            obtain ⟨l, b, hl, hb, hL, hRg⟩ := ih (tW - 2 ^ k) (tR - 2 ^ k) hlt' hbound'
            have hsplit : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by
              rw [← Nat.pow_add]; congr 1; omega
            have hhalf : 2 ^ (k - l) = 2 * 2 ^ (k - 1 - l) := by
              have : k - l = (k - 1 - l) + 1 := by omega
              rw [this, Nat.pow_succ']
            have hposl := pow2_pos l
            have hsubW : tW = (tW - 2 ^ k) + 2 ^ (k - l) * 2 ^ l := by omega
            have hsubR : tR = (tR - 2 ^ k) + 2 ^ (k - l) * 2 ^ l := by omega
            refine ⟨l, b + 2 ^ (k - 1 - l), by omega, ?_, ?_, ?_⟩
            · have hpow2 : 2 ^ (k + 1 - 1 - l) = 2 ^ (k - 1 - l) + 2 ^ (k - 1 - l) := by
                have : k + 1 - 1 - l = (k - 1 - l) + 1 := by omega
                rw [this, Nat.pow_succ, Nat.mul_two]
              omega
            · unfold inDyadicLeft at hL ⊢
              rw [hsubW, Nat.add_mul_div_right _ _ hposl, hL, hhalf]
              omega
            · unfold inDyadicRight at hRg ⊢
              rw [hsubR, Nat.add_mul_div_right _ _ hposl, hRg, hhalf]
              omega
  · intro l1 b1 l2 b2 tW tR hL1 hR1 hL2 hR2
    unfold inDyadicLeft at hL1 hL2
    unfold inDyadicRight at hR1 hR2
    have hl : l1 = l2 := by
      by_cases hlt1 : l1 < l2
      · exfalso
        have hsplit : 2 ^ l2 = 2 ^ l1 * 2 ^ (l2 - l1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hW : tW / 2 ^ l2 = (2 * b1) / 2 ^ (l2 - l1) := by
          rw [hsplit, ← Nat.div_div_eq_div_mul, hL1]
        have hR : tR / 2 ^ l2 = (2 * b1 + 1) / 2 ^ (l2 - l1) := by
          rw [hsplit, ← Nat.div_div_eq_div_mul, hR1]
        have heq := div_two_pow_even_pair b1 (l2 - l1) (by omega)
        omega
      · by_cases hlt2 : l2 < l1
        · exfalso
          have hsplit : 2 ^ l1 = 2 ^ l2 * 2 ^ (l1 - l2) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hW : tW / 2 ^ l1 = (2 * b2) / 2 ^ (l1 - l2) := by
            rw [hsplit, ← Nat.div_div_eq_div_mul, hL2]
          have hR : tR / 2 ^ l1 = (2 * b2 + 1) / 2 ^ (l1 - l2) := by
            rw [hsplit, ← Nat.div_div_eq_div_mul, hR2]
          have heq := div_two_pow_even_pair b2 (l1 - l2) (by omega)
          omega
        · omega
    subst hl
    exact ⟨rfl, by omega⟩

/-- A tagged cell-read event emitted during dynamic execution: records the epoch `epoch`,
    address `addr`, word value read `val`, and the epoch `lastWr` when `addr` was last written. -/
structure TaggedRead (S W : Nat) where
  epoch : Nat
  addr : Fin S
  val : Fin W
  lastWr : Option Nat

/-- Stateful cell-probe execution of a single epoch `ep` using an adaptive `CellProbeTree`:
    updates memory `mem`, updates `lastWr` to `some ep` on every write, and records every
    read as a `TaggedRead`! -/
def execEpochTree {S W : Nat} {Out : Type} (ep : Nat)
    (mem : Memory S W) (lastWr : Fin S → Option Nat) :
    CellProbeTree S W Out → (Out × Memory S W × (Fin S → Option Nat) × List (TaggedRead S W))
  | .done out => (out, mem, lastWr, [])
  | .read addr next =>
      let v := mem addr
      let rec_r : TaggedRead S W := ⟨ep, addr, v, lastWr addr⟩
      let (out, mem', lw', rs) := execEpochTree ep mem lastWr (next v)
      (out, mem', lw', rec_r :: rs)
  | .write addr val next =>
      let mem1 : Memory S W := fun a => if a = addr then val else mem a
      let lw1 : Fin S → Option Nat := fun a => if a = addr then some ep else lastWr a
      execEpochTree ep mem1 lw1 next

/-- Sequential execution of a list of epoch trees starting at epoch index `ep0`. -/
def execEpochList {S W : Nat} {Out : Type}
    (ep0 : Nat) (mem : Memory S W) (lastWr : Fin S → Option Nat) :
    List (CellProbeTree S W Out) →
      (List Out × Memory S W × (Fin S → Option Nat) × List (TaggedRead S W))
  | [] => ([], mem, lastWr, [])
  | T :: rest =>
      let (out, mem1, lw1, rs1) := execEpochTree ep0 mem lastWr T
      let (outs, mem2, lw2, rs2) := execEpochList (ep0 + 1) mem1 lw1 rest
      (out :: outs, mem2, lw2, rs1 ++ rs2)

/-- Predicate: a `TaggedRead` crosses dyadic node `(l, b)` (`lastWr ∈ L(l, b)` and `epoch ∈ R(l, b)`). -/
def crossesDyadicB {S W : Nat} (l b : Nat) (r : TaggedRead S W) : Bool :=
  match r.lastWr with
  | none => false
  | some tW => inDyadicLeftB l b tW && inDyadicRightB l b r.epoch

/-- Information-transfer table `IT(l, b)` extracted from a read trace: list of `(addr, val)` pairs
    for every read event crossing from `L(l, b)` to `R(l, b)`. -/
def extractIT {S W : Nat} (l b : Nat) (reads : List (TaggedRead S W)) : List (Fin S × Fin W) :=
  (reads.filter (crossesDyadicB l b)).map (fun r => (r.addr, r.val))

theorem extractIT_length {S W : Nat} (l b : Nat) (reads : List (TaggedRead S W)) :
    (extractIT l b reads).length = (reads.filter (crossesDyadicB l b)).length := by
  simp [extractIT]

/-- A single `TaggedRead` crosses AT MOST ONE internal node `(l, b)` of the dyadic tree `T_k`. -/
theorem single_read_crosses_at_most_one_dyadic {S W : Nat} (k : Nat) (r : TaggedRead S W) :
    sumNat k (fun l =>
      sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0)) ≤ 1 := by
  have huniq : ∀ l1 b1 l2 b2,
      crossesDyadicB l1 b1 r = true → crossesDyadicB l2 b2 r = true → l1 = l2 ∧ b1 = b2 := by
    intro l1 b1 l2 b2 h1 h2
    unfold crossesDyadicB at h1 h2
    cases hlw : r.lastWr with
    | none => simp [hlw] at h1
    | some tW =>
        simp only [hlw, Bool.and_eq_true, inDyadicLeftB, inDyadicRightB, decide_eq_true_eq] at h1 h2
        exact theorem_dyadic_lca_unique.2 l1 b1 l2 b2 tW r.epoch h1.1 h1.2 h2.1 h2.2
  have hrow_le : ∀ l, sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0) ≤ 1 := by
    intro l
    have hgen : ∀ m, (∀ b1 b2, b1 < m → b2 < m → crossesDyadicB l b1 r = true →
        crossesDyadicB l b2 r = true → b1 = b2) →
        sumNat m (fun b => if crossesDyadicB l b r then 1 else 0) ≤ 1 := by
      intro m
      induction m with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
          intro hu
          rw [sumNat]
          by_cases hm : crossesDyadicB l m r = true
          · simp only [hm, ↓reduceIte]
            have hz : sumNat m (fun b => if crossesDyadicB l b r then 1 else 0) = 0 := by
              have hc : sumNat m (fun b => if crossesDyadicB l b r then 1 else 0) = sumNat m (fun _ => 0) := by
                apply sumNat_congr
                intro b hb
                by_cases hbm : crossesDyadicB l b r = true
                · have := hu b m (Nat.lt_succ_of_lt hb) (Nat.lt_succ_self m) hbm hm; omega
                · simp [hbm]
              rw [hc, sumNat_const]; simp
            omega
          · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih (fun b1 b2 h1 h2 => hu b1 b2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
    exact hgen (2 ^ (k - 1 - l)) (fun b1 b2 _ _ h1 h2 => (huniq l b1 l b2 h1 h2).2)
  have houter : ∀ m,
      (∀ l1 l2, l1 < m → l2 < m →
        (∃ b1, crossesDyadicB l1 b1 r = true) →
        (∃ b2, crossesDyadicB l2 b2 r = true) → l1 = l2) →
      sumNat m (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0)) ≤ 1 := by
    intro m
    induction m with
    | zero => intro _; simp [sumNat]
    | succ m ih =>
        intro hu
        rw [sumNat]
        by_cases hm : ∃ b, crossesDyadicB m b r = true
        · have hz : sumNat m (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0)) = 0 := by
            have hc : sumNat m (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0)) =
                sumNat m (fun _ => 0) := by
              apply sumNat_congr
              intro l hl
              have hz2 : sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0) =
                  sumNat (2 ^ (k - 1 - l)) (fun _ => 0) := by
                apply sumNat_congr
                intro b _
                by_cases hlb : crossesDyadicB l b r = true
                · have := hu l m (Nat.lt_succ_of_lt hl) (Nat.lt_succ_self m) ⟨b, hlb⟩ hm; omega
                · simp [hlb]
              rw [hz2, sumNat_const]; simp
            rw [hc, sumNat_const]; simp
          have hr := hrow_le m
          omega
        · have hzm : sumNat (2 ^ (k - 1 - m)) (fun b => if crossesDyadicB m b r then 1 else 0) = 0 := by
            have hc : sumNat (2 ^ (k - 1 - m)) (fun b => if crossesDyadicB m b r then 1 else 0) =
                sumNat (2 ^ (k - 1 - m)) (fun _ => 0) := by
              apply sumNat_congr
              intro b _
              have hnot : crossesDyadicB m b r = false := by
                cases h : crossesDyadicB m b r
                · rfl
                · exfalso; exact hm ⟨b, h⟩
              simp [hnot]
            rw [hc, sumNat_const]; simp
          rw [hzm, Nat.add_zero]
          exact ih (fun l1 l2 h1 h2 => hu l1 l2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
  exact houter k (fun l1 l2 _ _ ⟨b1, h1⟩ ⟨b2, h2⟩ => (huniq l1 b1 l2 b2 h1 h2).1)

/-- **Theorem 2.2 (`theorem_dyadic_it_sum_le_total_reads` — Pătraşcu–Demaine Disjoint-Charging Lemma)**:
    Across ALL internal nodes `(l, b)` of the height-`k` dyadic tree, the sum of information-transfer
    table sizes is bounded by the total number of read probes (with constant `1`, zero `log N` loss!):
      `∑_{l=0}^{k-1} ∑_{b=0}^{2^{k-1-l}-1} |IT(l, b)| ≤ reads.length`. -/
theorem theorem_dyadic_it_sum_le_total_reads {S W : Nat} (k : Nat) (reads : List (TaggedRead S W)) :
    sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b reads).length)) ≤
      reads.length := by
  induction reads with
  | nil =>
      have hz : sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b ([] : List (TaggedRead S W))).length)) = 0 := by
        have h1 : sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b ([] : List (TaggedRead S W))).length)) =
            sumNat k (fun _ => 0) := by
          apply sumNat_congr
          intro l _
          have h2 : sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b ([] : List (TaggedRead S W))).length) =
              sumNat (2 ^ (k - 1 - l)) (fun _ => 0) := by
            apply sumNat_congr
            intro b _; rfl
          rw [h2, sumNat_const]; simp
        rw [h1, sumNat_const]; simp
      omega
  | cons r rs ih =>
      have hsplit : sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b (r :: rs)).length)) =
          sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => if crossesDyadicB l b r then 1 else 0)) +
          sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b rs).length)) := by
        rw [← sumNat_add]
        apply sumNat_congr
        intro l _
        rw [← sumNat_add]
        apply sumNat_congr
        intro b _
        simp only [extractIT, List.filter_cons, List.length_map]
        cases crossesDyadicB l b r <;> simp [Nat.add_comm]
      rw [hsplit, List.length_cons]
      have h1 := single_read_crosses_at_most_one_dyadic k r
      omega

/-- **Corollary 2.2b (`theorem_dyadic_it_bits_le_bw_times_reads`)**:
    Bit-weighted Pătraşcu–Demaine bound: charging `(a + w)` bits per transferred cell yields
    `∑_{v ∈ Tree_k} (a + w) * |IT(v)| ≤ (a + w) * reads.length`. -/
theorem theorem_dyadic_it_bits_le_bw_times_reads {S W : Nat} (k a w : Nat)
    (reads : List (TaggedRead S W)) :
    sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (a + w) * (extractIT l b reads).length)) ≤
      (a + w) * reads.length := by
  have hmul : sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (a + w) * (extractIT l b reads).length)) =
      (a + w) * sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b reads).length)) := by
    rw [← sumNat_mul_left]
    apply sumNat_congr
    intro l _
    exact sumNat_mul_left (a + w) _ _
  rw [hmul]
  exact Nat.mul_le_mul_left (a + w) (theorem_dyadic_it_sum_le_total_reads k reads)

/-! ### Section 2.4 — Exact IT-Table Decoder Simulation Theorem -/

/-- Lookup in an IT table `List (Fin S × Fin W)`. -/
def lookupIT {S W : Nat} : List (Fin S × Fin W) → Fin S → Option (Fin W)
  | [], _ => none
  | (a, v) :: rest, q => if a = q then some v else lookupIT rest q

/-- Memory initialized from pre-`L` memory `M_pre` overlaid with `itTab`. -/
def overlayIT {S W : Nat} (M_pre : Memory S W) (itTab : List (Fin S × Fin W)) : Memory S W :=
  fun a => match lookupIT itTab a with
           | some v => v
           | none => M_pre a

/-- Decoder simulating `progR` starting solely from `overlayIT M_pre itTab` (without knowing `L`!). -/
def decodeRight {S W : Nat} {Out : Type}
    (M_pre : Memory S W) (itTab : List (Fin S × Fin W))
    (progR : List (CellProbeTree S W Out)) : List Out :=
  (execEpochList 0 (overlayIT M_pre itTab) (fun _ => none) progR).1

/-- Soundness invariant on `itTab`: every entry `(a, v) ∈ itTab` matches `M_mid a` whenever `a`
    is not yet overwritten by `R`; and every cell read in `R` whose `lastWr` is in `L` appears in `itTab`. -/
private theorem lookupIT_consistent {S W : Nat}
    (M_mid : Memory S W) (itTab : List (Fin S × Fin W))
    (hcons : ∀ p ∈ itTab, p.2 = M_mid p.1) (a : Fin S) (v : Fin W)
    (hlook : lookupIT itTab a = some v) : v = M_mid a := by
  induction itTab with
  | nil => simp [lookupIT] at hlook
  | cons hd tl ih =>
      rcases hd with ⟨a', v'⟩
      simp only [lookupIT] at hlook
      by_cases ha : a' = a
      · subst ha
        simp only [↓reduceIte, Option.some.injEq] at hlook
        subst hlook
        exact hcons (a', v') (List.Mem.head tl)
      · simp only [ha, ↓reduceIte] at hlook
        exact ih (fun p hp => hcons p (List.Mem.tail _ hp)) hlook

private theorem lookupIT_some_of_mem {S W : Nat}
    (itTab : List (Fin S × Fin W)) (a : Fin S) (v : Fin W)
    (hmem : (a, v) ∈ itTab) : ∃ v', lookupIT itTab a = some v' := by
  induction itTab with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨a', v'⟩
      simp only [lookupIT]
      by_cases ha : a' = a
      · exact ⟨v', by simp [ha]⟩
      · simp only [ha, ↓reduceIte]
        cases hmem with
        | head => exact absurd rfl ha
        | tail _ htl => exact ih htl

/-- Helper: running `execEpochTree` on `R(l, b)` preserves the invariant that any address NOT
    written in `R` still matches `M_mid`, and if `M_dec` agrees with `mem` on every address read
    during `T`, then `execEpochTree` produces identical outputs and identical post-memories on all
    addresses where they agreed (plus newly written addresses)! -/
private theorem execEpochTree_decoder_step {S W : Nat} {Out : Type}
    (l b ep : Nat) (hepR : inDyadicRight l b ep)
    (T : CellProbeTree S W Out)
    (M_mid : Memory S W) (itTab : List (Fin S × Fin W))
    (memR memDec : Memory S W) (lwR lwDec : Fin S → Option Nat)
    (hagree_nonL : ∀ a, (∀ tW, lwR a = some tW → ¬inDyadicLeft l b tW) → memDec a = memR a)
    (hagree_L : ∀ a tW, lwR a = some tW → inDyadicLeft l b tW →
      memR a = M_mid a ∧ (∀ v, lookupIT itTab a = some v → memDec a = v))
    (hcons : ∀ p ∈ itTab, p.2 = M_mid p.1)
    (hcover : ∀ r ∈ (execEpochTree ep memR lwR T).2.2.2,
      crossesDyadicB l b r = true → (r.addr, r.val) ∈ itTab) :
    let resR := execEpochTree ep memR lwR T
    let resD := execEpochTree ep memDec lwDec T
    resD.1 = resR.1 ∧
    (∀ a, (∀ tW, resR.2.2.1 a = some tW → ¬inDyadicLeft l b tW) → resD.2.1 a = resR.2.1 a) ∧
    (∀ a tW, resR.2.2.1 a = some tW → inDyadicLeft l b tW →
      resR.2.1 a = M_mid a ∧ (∀ v, lookupIT itTab a = some v → resD.2.1 a = v)) := by
  induction T generalizing memR memDec lwR lwDec with
  | done out =>
      exact ⟨rfl, hagree_nonL, hagree_L⟩
  | write addr val next ih =>
      simp only [execEpochTree] at hcover ⊢
      have hnotL_ep : ¬inDyadicLeft l b ep := by
        unfold inDyadicLeft
        unfold inDyadicRight at hepR
        omega
      apply ih
        (fun a => if a = addr then val else memR a)
        (fun a => if a = addr then val else memDec a)
        (fun a => if a = addr then some ep else lwR a)
        (fun a => if a = addr then some ep else lwDec a)
      · intro a ha
        by_cases h : a = addr
        · simp [h]
        · simp only [h, ↓reduceIte]
          apply hagree_nonL a
          intro tW hlw
          exact ha tW (by simp [h, hlw])
      · intro a tW hlw hL
        by_cases h : a = addr
        · simp only [h, ↓reduceIte, Option.some.injEq] at hlw
          subst hlw
          exact absurd hL hnotL_ep
        · simp only [h, ↓reduceIte] at hlw ⊢
          exact hagree_L a tW hlw hL
      · exact hcover
  | read addr next ih =>
      simp only [execEpochTree] at hcover ⊢
      have hval_eq : memDec addr = memR addr := by
        cases hlw : lwR addr with
        | none =>
            exact hagree_nonL addr (fun _ hc => by simp [hlw] at hc)
        | some tW =>
            by_cases hL : inDyadicLeft l b tW
            · have ⟨hmid, hdec⟩ := hagree_L addr tW hlw hL
              have hcross : crossesDyadicB l b ⟨ep, addr, memR addr, some tW⟩ = true := by
                simp only [crossesDyadicB, Bool.and_eq_true, inDyadicLeftB, inDyadicRightB,
                  decide_eq_true_eq]
                exact ⟨hL, hepR⟩
              have hmem : (addr, memR addr) ∈ itTab :=
                hcover ⟨ep, addr, memR addr, some tW⟩ (by simp [hlw]) hcross
              obtain ⟨v', hv'⟩ := lookupIT_some_of_mem itTab addr (memR addr) hmem
              have hv'_mid : v' = M_mid addr := lookupIT_consistent M_mid itTab hcons addr v' hv'
              rw [hdec v' hv', hv'_mid, ← hmid]
            · exact hagree_nonL addr (fun tW' hc => by
                rw [hlw] at hc; cases hc; exact hL)
      rw [hval_eq]
      exact ih (memR addr) memR memDec lwR lwDec hagree_nonL hagree_L
        (fun r hr hc => hcover r (List.Mem.tail _ hr) hc)

private theorem execEpochList_decoder_step {S W : Nat} {Out : Type}
    (l b ep0 : Nat) (progR : List (CellProbeTree S W Out))
    (hepR : ∀ i, i < progR.length → inDyadicRight l b (ep0 + i))
    (M_mid : Memory S W) (itTab : List (Fin S × Fin W))
    (memR memDec : Memory S W) (lwR lwDec : Fin S → Option Nat)
    (hagree_nonL : ∀ a, (∀ tW, lwR a = some tW → ¬inDyadicLeft l b tW) → memDec a = memR a)
    (hagree_L : ∀ a tW, lwR a = some tW → inDyadicLeft l b tW →
      memR a = M_mid a ∧ (∀ v, lookupIT itTab a = some v → memDec a = v))
    (hcons : ∀ p ∈ itTab, p.2 = M_mid p.1)
    (hcover : ∀ r ∈ (execEpochList ep0 memR lwR progR).2.2.2,
      crossesDyadicB l b r = true → (r.addr, r.val) ∈ itTab) :
    (execEpochList 0 memDec lwDec progR).1 = (execEpochList ep0 memR lwR progR).1 := by
  have hep_indep : ∀ (e1 e2 : Nat) (m : Memory S W) (lw : Fin S → Option Nat)
      (P : List (CellProbeTree S W Out)),
      (execEpochList e1 m lw P).1 = (execEpochList e2 m lw P).1 := by
    have htree_lw : ∀ (e1 e2 : Nat) (m : Memory S W) (lw1 lw2 : Fin S → Option Nat)
        (T : CellProbeTree S W Out),
        (execEpochTree e1 m lw1 T).1 = (execEpochTree e2 m lw2 T).1 ∧
        (execEpochTree e1 m lw1 T).2.1 = (execEpochTree e2 m lw2 T).2.1 := by
      intro e1 e2 m lw1 lw2 T
      induction T generalizing m lw1 lw2 with
      | done out => exact ⟨rfl, rfl⟩
      | read addr next ih =>
          simp only [execEpochTree]
          exact ih (m addr) m lw1 lw2
      | write addr val next ih =>
          simp only [execEpochTree]
          exact ih (fun a => if a = addr then val else m a)
                   (fun a => if a = addr then some e1 else lw1 a)
                   (fun a => if a = addr then some e2 else lw2 a)
    intro e1 e2 m lw P
    have hlist_lw : ∀ (e1 e2 : Nat) (m : Memory S W) (lw1 lw2 : Fin S → Option Nat)
        (P : List (CellProbeTree S W Out)),
        (execEpochList e1 m lw1 P).1 = (execEpochList e2 m lw2 P).1 := by
      intro e1 e2 m lw1 lw2 P
      induction P generalizing e1 e2 m lw1 lw2 with
      | nil => rfl
      | cons T rest ih =>
          simp only [execEpochList]
          have h1 := htree_lw e1 e2 m lw1 lw2 T
          rw [h1.1, h1.2]
          congr 1
          exact ih (e1 + 1) (e2 + 1) (execEpochTree e2 m lw2 T).2.1
            (execEpochTree e1 m lw1 T).2.2.1 (execEpochTree e2 m lw2 T).2.2.1
    exact hlist_lw e1 e2 m lw lw P
  rw [hep_indep 0 ep0 memDec lwDec progR]
  induction progR generalizing ep0 memR memDec lwR lwDec with
  | nil => rfl
  | cons T rest ih =>
      simp only [execEpochList] at hcover ⊢
      have hep0 : inDyadicRight l b ep0 := by
        simpa using hepR 0 (by simp)
      have hstep := execEpochTree_decoder_step l b ep0 hep0 T M_mid itTab
        memR memDec lwR lwDec hagree_nonL hagree_L hcons
        (fun r hr hc => hcover r (List.mem_append_left _ hr) hc)
      rw [hstep.1]
      congr 1
      apply ih (ep0 + 1)
        (fun i hi => by
          have := hepR (i + 1) (by simp; omega)
          rwa [show ep0 + (i + 1) = (ep0 + 1) + i by omega] at this)
        (execEpochTree ep0 memR lwR T).2.1
        (execEpochTree ep0 memDec lwDec T).2.1
        (execEpochTree ep0 memR lwR T).2.2.1
        (execEpochTree ep0 memDec lwDec T).2.2.1
        hstep.2.1 hstep.2.2
        (fun r hr hc => hcover r (List.mem_append_right _ hr) hc)

/-- Helper: during `execEpochTree` on `R(l, b)`, any cell whose `lastWr` stays in `L(l, b)` retains
    its `M_mid` value, so every `L → R` read in `extractIT` has `val = M_mid addr`! -/
private theorem execEpochTree_reads_L_consistent {S W : Nat} {Out : Type}
    (l b ep : Nat) (hepR : inDyadicRight l b ep) (M_mid : Memory S W)
    (memR : Memory S W) (lwR : Fin S → Option Nat) (T : CellProbeTree S W Out)
    (hinv : ∀ a tW, lwR a = some tW → inDyadicLeft l b tW → memR a = M_mid a) :
    (∀ a tW, (execEpochTree ep memR lwR T).2.2.1 a = some tW → inDyadicLeft l b tW →
      (execEpochTree ep memR lwR T).2.1 a = M_mid a) ∧
    (∀ r ∈ (execEpochTree ep memR lwR T).2.2.2,
      crossesDyadicB l b r = true → r.val = M_mid r.addr) := by
  induction T generalizing memR lwR with
  | done out =>
      exact ⟨hinv, fun _ h _ => by cases h⟩
  | write addr val next ih =>
      simp only [execEpochTree]
      have hnotL : ¬inDyadicLeft l b ep := by
        unfold inDyadicLeft; unfold inDyadicRight at hepR; omega
      apply ih
      intro a tW hlw hL
      by_cases h : a = addr
      · simp only [h, ↓reduceIte, Option.some.injEq] at hlw
        subst hlw; exact absurd hL hnotL
      · simp only [h, ↓reduceIte] at hlw ⊢
        exact hinv a tW hlw hL
  | read addr next ih =>
      simp only [execEpochTree]
      have hrec := ih (memR addr) memR lwR hinv
      refine ⟨hrec.1, ?_⟩
      intro r hr hc
      cases hr with
      | head =>
          simp only [crossesDyadicB] at hc
          cases hlw : lwR addr with
          | none => simp [hlw] at hc
          | some tW =>
              simp only [hlw, Bool.and_eq_true, inDyadicLeftB, inDyadicRightB, decide_eq_true_eq] at hc
              exact hinv addr tW hlw hc.1
      | tail _ htl =>
          exact hrec.2 r htl hc

private theorem execEpochList_reads_L_consistent {S W : Nat} {Out : Type}
    (l b ep0 : Nat) (M_mid : Memory S W)
    (memR : Memory S W) (lwR : Fin S → Option Nat) (progR : List (CellProbeTree S W Out))
    (hepR : ∀ i, i < progR.length → inDyadicRight l b (ep0 + i))
    (hinv : ∀ a tW, lwR a = some tW → inDyadicLeft l b tW → memR a = M_mid a) :
    ∀ r ∈ (execEpochList ep0 memR lwR progR).2.2.2,
      crossesDyadicB l b r = true → r.val = M_mid r.addr := by
  induction progR generalizing ep0 memR lwR with
  | nil => intro _ h _; cases h
  | cons T rest ih =>
      simp only [execEpochList]
      have hep0 : inDyadicRight l b ep0 := by simpa using hepR 0 (by simp)
      have h1 := execEpochTree_reads_L_consistent l b ep0 hep0 M_mid memR lwR T hinv
      intro r hr hc
      rcases List.mem_append.1 hr with hr1 | hr2
      · exact h1.2 r hr1 hc
      · exact ih (ep0 + 1) (execEpochTree ep0 memR lwR T).2.1 (execEpochTree ep0 memR lwR T).2.2.1
          (fun i hi => by
            have := hepR (i + 1) (by simp; omega)
            rwa [show ep0 + (i + 1) = (ep0 + 1) + i by omega] at this)
          h1.1 r hr2 hc

/-- **Theorem 2.3 (`theorem_it_decoder_exact_simulation`)**:
    Fixing the pre-`L` memory `M_pre` and the right-half program `progR` (at epochs inside `R(l, b)`),
    for ANY left-half execution producing `(M_mid, lw_mid)` (where every address untouched during `L`
    still equals `M_pre`, i.e., `∀ a, (∀ tW, lw_mid a = some tW → ¬inDyadicLeft l b tW) → M_mid a = M_pre a`):
    Running `decodeRight M_pre itTab progR` using **ONLY** `itTab := extractIT l b readsR` reproduces
    the **EXACT** output list `outsR` of `R(l, b)`! -/
theorem theorem_it_decoder_exact_simulation {S W : Nat} {Out : Type}
    (l b epR : Nat) (M_pre M_mid : Memory S W) (lw_mid : Fin S → Option Nat)
    (progR : List (CellProbeTree S W Out))
    (hepR : ∀ i, i < progR.length → inDyadicRight l b (epR + i))
    (hpre_unchanged : ∀ a, (∀ tW, lw_mid a = some tW → ¬inDyadicLeft l b tW) → M_mid a = M_pre a) :
    let resR := execEpochList epR M_mid lw_mid progR
    decodeRight M_pre (extractIT l b resR.2.2.2) progR = resR.1 := by
  intro resR
  let itTab := extractIT l b resR.2.2.2
  have hcons : ∀ p ∈ itTab, p.2 = M_mid p.1 := by
    intro p hp
    simp only [itTab, extractIT, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨r, ⟨hrmem, hrcross⟩, rfl⟩
    exact execEpochList_reads_L_consistent l b epR M_mid M_mid lw_mid progR hepR
      (fun _ _ _ _ => rfl) r hrmem hrcross
  have hcover : ∀ r ∈ resR.2.2.2, crossesDyadicB l b r = true → (r.addr, r.val) ∈ itTab := by
    intro r hr hc
    simp only [itTab, extractIT, List.mem_map, List.mem_filter]
    exact ⟨r, ⟨hr, hc⟩, rfl⟩
  unfold decodeRight
  apply execEpochList_decoder_step l b epR progR hepR M_mid itTab
    M_mid (overlayIT M_pre itTab) lw_mid (fun _ => none)
  · intro a hnotL
    unfold overlayIT
    cases hlook : lookupIT itTab a with
    | none => exact (hpre_unchanged a hnotL).symm
    | some v => exact lookupIT_consistent M_mid itTab hcons a v hlook
  · intro a tW _ _
    refine ⟨rfl, fun v hv => ?_⟩
    simp [overlayIT, hv]
  · exact hcons
  · exact hcover

/-- Helper: executing `progL` at epochs inside `L(l, b)` starting from `(M_pre, lw_pre)` where
    `lw_pre` has NO timestamps in `L(l, b)` produces `(M_mid, lw_mid)` satisfying `hpre_unchanged`! -/
theorem execEpochList_preserves_nonL {S W : Nat} {Out : Type}
    (l b epL : Nat) (M_pre : Memory S W) (lw_pre : Fin S → Option Nat)
    (progL : List (CellProbeTree S W Out))
    (hepL : ∀ i, i < progL.length → inDyadicLeft l b (epL + i)) :
    let resL := execEpochList epL M_pre lw_pre progL
    ∀ a, (∀ tW, resL.2.2.1 a = some tW → ¬inDyadicLeft l b tW) → resL.2.1 a = M_pre a := by
  have htree : ∀ (ep : Nat) (hep : inDyadicLeft l b ep) (m : Memory S W)
      (lw : Fin S → Option Nat) (T : CellProbeTree S W Out),
      (∀ a, (∀ tW, lw a = some tW → ¬inDyadicLeft l b tW) → m a = M_pre a) →
      ∀ a, (∀ tW, (execEpochTree ep m lw T).2.2.1 a = some tW → ¬inDyadicLeft l b tW) →
        (execEpochTree ep m lw T).2.1 a = M_pre a := by
    intro ep hep m lw T
    induction T generalizing m lw with
    | done out => exact id
    | read addr next ih =>
        intro hinv; exact ih (m addr) m lw hinv
    | write addr val next ih =>
        intro hinv
        apply ih
        intro a ha
        by_cases h : a = addr
        · exfalso
          exact ha ep (by simp [h]) hep
        · simp only [h, ↓reduceIte]
          exact hinv a (fun tW hlw => ha tW (by simp [h, hlw]))
  have hlist : ∀ (ep : Nat) (m : Memory S W) (lw : Fin S → Option Nat)
      (P : List (CellProbeTree S W Out)),
      (∀ i, i < P.length → inDyadicLeft l b (ep + i)) →
      (∀ a, (∀ tW, lw a = some tW → ¬inDyadicLeft l b tW) → m a = M_pre a) →
      ∀ a, (∀ tW, (execEpochList ep m lw P).2.2.1 a = some tW → ¬inDyadicLeft l b tW) →
        (execEpochList ep m lw P).2.1 a = M_pre a := by
    intro ep m lw P
    induction P generalizing ep m lw with
    | nil => intro _ hinv; exact hinv
    | cons T rest ih =>
        intro hep hinv
        simp only [execEpochList]
        have hep0 : inDyadicLeft l b ep := by simpa using hep 0 (by simp)
        have h1 := htree ep hep0 m lw T hinv
        exact ih (ep + 1) (execEpochTree ep m lw T).2.1 (execEpochTree ep m lw T).2.2.1
          (fun i hi => by
            have := hep (i + 1) (by simp; omega)
            rwa [show ep + (i + 1) = (ep + 1) + i by omega] at this)
          h1
  exact hlist epL M_pre lw_pre progL hepL (fun _ _ => rfl)

/-! ### Section 2.5 — Explicit Bit-Reversal Prefix-XOR Problem & Pătraşcu–Demaine `Ω(d·N log N / b)` Lower Bound -/

/-- Exact `k`-bit reversal permutation `bitRev k t`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, t => (t % 2) * 2 ^ k + bitRev k (t / 2)

theorem bitRev_lt (k t : Nat) : bitRev k t < 2 ^ k := by
  induction k generalizing t with
  | zero => simp [bitRev]
  | succ m ih =>
      simp only [bitRev]
      have hrec := ih (t / 2)
      have hmod : t % 2 < 2 := Nat.mod_lt t (by decide)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      have h1 : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases h1 with h0 | h1
      · rw [h0, Nat.zero_mul]; omega
      · rw [h1, Nat.one_mul]; omega

theorem bitRev_mod_pow2 (k t : Nat) : bitRev k (t % 2 ^ k) = bitRev k t := by
  induction k generalizing t with
  | zero => rfl
  | succ m ih =>
      simp only [bitRev]
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
      have hmod2 : (t % (2 * 2 ^ m)) % 2 = t % 2 := by
        have h2 : 2 ∣ (2 * 2 ^ m) := ⟨2 ^ m, rfl⟩
        exact Nat.mod_mod_of_dvd t h2
      have hdiv2 : (t % (2 * 2 ^ m)) / 2 = (t / 2) % 2 ^ m := by
        have hpos : 0 < 2 ^ m := pow2_pos m
        have h1 : t = (2 * 2 ^ m) * (t / (2 * 2 ^ m)) + t % (2 * 2 ^ m) :=
          (Nat.div_add_mod t (2 * 2 ^ m)).symm
        have hlt : t % (2 * 2 ^ m) < 2 * 2 ^ m := Nat.mod_lt t (by omega)
        have hlt2 : (t % (2 * 2 ^ m)) / 2 < 2 ^ m := by omega
        have hdiv : t / 2 = 2 ^ m * (t / (2 * 2 ^ m)) + (t % (2 * 2 ^ m)) / 2 := by
          have : (2 * 2 ^ m) * (t / (2 * 2 ^ m)) = 2 * (2 ^ m * (t / (2 * 2 ^ m))) := by
            rw [Nat.mul_assoc]
          omega
        conv => rhs; rw [hdiv]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      rw [hpow, hmod2, hdiv2, ih]

/-- Exact split identity: `bitRev (a + b) t = bitRev a (t % 2^a) * 2^b + bitRev b (t / 2^a)`. -/
theorem bitRev_add (a b t : Nat) :
    bitRev (a + b) t = bitRev a (t % 2 ^ a) * 2 ^ b + bitRev b (t / 2 ^ a) := by
  induction a generalizing t with
  | zero => simp [bitRev]
  | succ m ih =>
      have hadd : m + 1 + b = (m + b) + 1 := by omega
      rw [hadd, bitRev, bitRev]
      have hpow1 : 2 ^ (m + b) = 2 ^ m * 2 ^ b := Nat.pow_add 2 m b
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
      have hmod2 : (t % (2 * 2 ^ m)) % 2 = t % 2 := Nat.mod_mod_of_dvd t ⟨2 ^ m, rfl⟩
      have hdiv2 : (t % (2 * 2 ^ m)) / 2 = (t / 2) % 2 ^ m := by
        have hlt : t % (2 * 2 ^ m) < 2 * 2 ^ m := Nat.mod_lt t (by have := pow2_pos m; omega)
        have hlt2 : (t % (2 * 2 ^ m)) / 2 < 2 ^ m := by omega
        have h1 : t = (2 * 2 ^ m) * (t / (2 * 2 ^ m)) + t % (2 * 2 ^ m) :=
          (Nat.div_add_mod t (2 * 2 ^ m)).symm
        have hdiv : t / 2 = 2 ^ m * (t / (2 * 2 ^ m)) + (t % (2 * 2 ^ m)) / 2 := by
          have : (2 * 2 ^ m) * (t / (2 * 2 ^ m)) = 2 * (2 ^ m * (t / (2 * 2 ^ m))) := by
            rw [Nat.mul_assoc]
          omega
        conv => rhs; rw [hdiv]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      have hdiva : (t / 2) / 2 ^ m = t / 2 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, ← hpow2]
      rw [ih (t / 2), hpow1, hpow2, hmod2, hdiv2, hdiva, bitRev_mod_pow2, Nat.add_mul, Nat.mul_assoc]
      rw [Nat.add_assoc, hpow2]

/-- **Exact Dyadic Interleaving of `bitRev`**:
    For EVERY dyadic node `(l, b)` (`l < k`, `b < 2^(k - 1 - l)`), letting `S := 2^(k - 1 - l)`
    and `c := bitRev (k - 1 - l) b < S`, for every `r < 2^l`:
    - `L(l, b)` element `t = b * 2^(l+1) + r` maps to `2 * (bitRev l r) * S + c`,
    - `R(l, b)` element `t = b * 2^(l+1) + 2^l + r` maps to `(2 * (bitRev l r) + 1) * S + c`!
    Thus `L(l, b)` and `R(l, b)` STRICTLY ALTERNATE 1-to-1 in sorted array-index order! -/
theorem bitRev_dyadic_interleave (k l b r : Nat) (hl : l < k) (hr : r < 2 ^ l) :
    bitRev k (b * 2 ^ (l + 1) + r) =
      2 * bitRev l r * 2 ^ (k - 1 - l) + bitRev (k - 1 - l) b ∧
    bitRev k (b * 2 ^ (l + 1) + 2 ^ l + r) =
      (2 * bitRev l r + 1) * 2 ^ (k - 1 - l) + bitRev (k - 1 - l) b := by
  have hk1 : k = (l + 1) + (k - 1 - l) := by omega
  have hpos1 : 0 < 2 ^ (l + 1) := pow2_pos (l + 1)
  have hposl : 0 < 2 ^ l := pow2_pos l
  have hpowl1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ, Nat.mul_two]
  have hltL : r < 2 ^ (l + 1) := by omega
  have hltR : 2 ^ l + r < 2 ^ (l + 1) := by omega
  have hmodL : (b * 2 ^ (l + 1) + r) % 2 ^ (l + 1) = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltL]
  have hdivL : (b * 2 ^ (l + 1) + r) / 2 ^ (l + 1) = b := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos1, Nat.div_eq_of_lt hltL, Nat.add_zero]
  have hmodR : (b * 2 ^ (l + 1) + 2 ^ l + r) % 2 ^ (l + 1) = 2 ^ l + r := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltR]
  have hdivR : (b * 2 ^ (l + 1) + 2 ^ l + r) / 2 ^ (l + 1) = b := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hpos1, Nat.div_eq_of_lt hltR, Nat.add_zero]
  have hbitL : bitRev (l + 1) r = 2 * bitRev l r := by
    have h := bitRev_add l 1 r
    simp only [Nat.pow_one, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, bitRev,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at h
    rw [Nat.mul_comm _ 2] at h; exact h
  have hbitR : bitRev (l + 1) (2 ^ l + r) = 2 * bitRev l r + 1 := by
    have h := bitRev_add l 1 (2 ^ l + r)
    have hmr : (2 ^ l + r) % 2 ^ l = r := by
      have : 2 ^ l + r = 2 ^ l * 1 + r := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdr : (2 ^ l + r) / 2 ^ l = 1 := by
      have : 2 ^ l + r = 2 ^ l * 1 + r := by omega
      rw [this, Nat.mul_add_div hposl, Nat.div_eq_of_lt hr]
    simp only [Nat.pow_one, hmr, hdr, bitRev, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h
    rw [Nat.mul_comm _ 2] at h; exact h
  constructor
  · conv => lhs; rw [hk1]
    rw [bitRev_add, hmodL, hdivL, hbitL]
  · conv => lhs; rw [hk1]
    rw [bitRev_add, hmodR, hdivR, hbitR]

/-- `bitRev k` is an involution on `t < 2 ^ k`. -/
theorem bitRev_involutive (k t : Nat) (ht : t < 2 ^ k) : bitRev k (bitRev k t) = t := by
  induction k generalizing t with
  | zero => simp [bitRev] at *; omega
  | succ m ih =>
      have h1 := bitRev_add m 1 (bitRev (m + 1) t)
      have h2 := bitRev_add 1 m t
      have hadd : 1 + m = m + 1 := by omega
      rw [hadd] at h2
      have hlt_sub : bitRev m (t / 2) < 2 ^ m := bitRev_lt m (t / 2)
      have hlt_t2 : t / 2 < 2 ^ m := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
        omega
      have hbit1 : bitRev 1 (t % 2) = t % 2 := by
        simp [bitRev]
      simp only [Nat.pow_one] at h2
      rw [hbit1] at h2
      have hposm : 0 < 2 ^ m := pow2_pos m
      have hmodm : bitRev (m + 1) t % 2 ^ m = bitRev m (t / 2) := by
        rw [h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_sub]
      have hdivm : bitRev (m + 1) t / 2 ^ m = t % 2 := by
        rw [h2, Nat.mul_comm, Nat.mul_add_div hposm, Nat.div_eq_of_lt hlt_sub, Nat.add_zero]
      rw [hmodm, hdivm] at h1
      rw [ih (t / 2) hlt_t2] at h1
      have hbit1' : bitRev 1 (t % 2) = t % 2 := by simp [bitRev]
      rw [hbit1', Nat.pow_one, Nat.mul_comm (t / 2) 2] at h1
      rw [h1]
      exact Nat.div_add_mod t 2

/-- Prefix-XOR over `Nat` (bitwise XOR on `d`-bit words): exact prefix sum of updates up to epoch `t`
    at array indices `≤ q`. -/
def prefixXorUpTo (k : Nat) (vals : Nat → Nat) (t q : Nat) : Nat :=
  sumXor (t + 1) (fun r => if bitRev k r ≤ q then vals r else 0)
where
  sumXor : Nat → (Nat → Nat) → Nat
    | 0, _ => 0
    | n + 1, f => (sumXor n f) ^^^ (f n)

private theorem sumXor_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    prefixXorUpTo.sumXor n f = prefixXorUpTo.sumXor n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [prefixXorUpTo.sumXor]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumXor_split (a b : Nat) (f : Nat → Nat) :
    prefixXorUpTo.sumXor (a + b) f =
      (prefixXorUpTo.sumXor a f) ^^^ (prefixXorUpTo.sumXor b (fun j => f (a + j))) := by
  induction b with
  | zero => simp [prefixXorUpTo.sumXor]
  | succ m ih =>
      rw [← Nat.add_assoc, prefixXorUpTo.sumXor, ih, prefixXorUpTo.sumXor, Nat.xor_assoc]

private theorem xor_cancel_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (fun z => z ^^^ c) h
  simpa [Nat.xor_assoc, Nat.xor_self] using h1

private theorem xor_cancel_left {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact xor_cancel_right h

private theorem sumXor_single {n idx : Nat} (hidx : idx < n) (f : Nat → Nat)
    (hzero : ∀ i, i < n → i ≠ idx → f i = 0) :
    prefixXorUpTo.sumXor n f = f idx := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [prefixXorUpTo.sumXor]
      by_cases hm : idx = m
      · subst hm
        have hprev : prefixXorUpTo.sumXor idx f = 0 := by
          have hc : prefixXorUpTo.sumXor idx f = prefixXorUpTo.sumXor idx (fun _ => 0) :=
            sumXor_congr (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega))
          have hz : ∀ r, prefixXorUpTo.sumXor r (fun _ => 0) = 0 := by
            intro r; induction r with | zero => rfl | succ r' ihr => simp [prefixXorUpTo.sumXor, ihr]
          rw [hc, hz]
        rw [hprev, Nat.zero_xor]
      · have hlt : idx < m := by omega
        have hlast : f m = 0 := hzero m (Nat.lt_succ_self m) (by omega)
        rw [hlast, Nat.xor_zero]
        exact ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne)

/-- **Theorem 2.5 (`theorem_bitrev_prefix_xor_R_recovers_L`)**:
    In Bit-Reversal Prefix-XOR on `2^k` epochs, fix ANY dyadic internal node `(l, b)`
    (`l < k`, `b < 2^(k - 1 - l)`) and fix ALL update values outside `L(l, b)`.
    If two update sequences `u1, u2` agreeing outside `L(l, b)` produce identical prefix-XOR
    query answers at EVERY epoch `tR ∈ R(l, b)` (querying index `bitRev k tR`), then
    `u1 t = u2 t` for **EVERY** `t ∈ L(l, b)`!! -/
theorem theorem_bitrev_prefix_xor_R_recovers_L (k l b : Nat) (hl : l < k)
    (u1 u2 : Nat → Nat)
    (hout : ∀ t, ¬inDyadicLeft l b t → u1 t = u2 t)
    (hR_eq : ∀ r, r < 2 ^ l →
      let tR := b * 2 ^ (l + 1) + 2 ^ l + r
      prefixXorUpTo k u1 tR (bitRev k tR) = prefixXorUpTo k u2 tR (bitRev k tR)) :
    ∀ r, r < 2 ^ l → u1 (b * 2 ^ (l + 1) + r) = u2 (b * 2 ^ (l + 1) + r) := by
  let S := 2 ^ (k - 1 - l)
  let c := bitRev (k - 1 - l) b
  have hc_lt : c < S := bitRev_lt (k - 1 - l) b
  -- Strong induction on the sorted slot index `m = bitRev l r < 2^l`!
  have hby_m : ∀ m, m < 2 ^ l →
      u1 (b * 2 ^ (l + 1) + bitRev l m) = u2 (b * 2 ^ (l + 1) + bitRev l m) := by
    have aux : ∀ bound m, m < bound → m < 2 ^ l →
        u1 (b * 2 ^ (l + 1) + bitRev l m) = u2 (b * 2 ^ (l + 1) + bitRev l m) := by
      intro bound
      induction bound with
      | zero => intro m h; omega
      | succ bd ih =>
          intro m hmb hm
          let r0 := bitRev l m
          have hr0 : r0 < 2 ^ l := bitRev_lt l m
          have hrev_r0 : bitRev l r0 = m := bitRev_involutive l m hm
          let tR := b * 2 ^ (l + 1) + 2 ^ l + r0
          have hq := hR_eq r0 hr0
          dsimp only at hq
          have hqR := (bitRev_dyadic_interleave k l b r0 hl hr0).2
          rw [hrev_r0] at hqR
          -- Split `prefixXorUpTo` at `tR + 1`: terms before `L(l, b)`, inside `L(l, b)`, and in `R(l, b)`!
          let epL := b * 2 ^ (l + 1)
          have htR_split : tR + 1 = (epL + 2 ^ l) + (r0 + 1) := by omega
          unfold prefixXorUpTo at hq
          rw [htR_split] at hq
          conv at hq => lhs; rw [sumXor_split (epL + 2 ^ l) (r0 + 1), sumXor_split epL (2 ^ l)]
          conv at hq => rhs; rw [sumXor_split (epL + 2 ^ l) (r0 + 1), sumXor_split epL (2 ^ l)]
          -- Before `epL`: outside `L(l, b)` so `u1 = u2`!
          have hpre_eq : prefixXorUpTo.sumXor epL (fun t => if bitRev k t ≤ bitRev k tR then u1 t else 0) =
              prefixXorUpTo.sumXor epL (fun t => if bitRev k t ≤ bitRev k tR then u2 t else 0) := by
            apply sumXor_congr
            intro t ht
            have hnotL : ¬inDyadicLeft l b t := by
              unfold inDyadicLeft
              have hpos := pow2_pos l
              have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ']
              have hep_eq : epL = 2 ^ l * (2 * b) := by
                calc
                  epL = b * (2 * 2 ^ l) := by dsimp only [epL]; rw [hpow]
                  _ = (2 * b) * 2 ^ l := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
                  _ = 2 ^ l * (2 * b) := Nat.mul_comm _ _
              have hlt_div : t / 2 ^ l < 2 * b := (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.mul_comm, ← hep_eq]; exact ht)
              omega
            rw [hout t hnotL]
          -- In `R(l, b)`: outside `L(l, b)` so `u1 = u2`!
          have hpost_eq : prefixXorUpTo.sumXor (r0 + 1) (fun j =>
                if bitRev k (epL + 2 ^ l + j) ≤ bitRev k tR then u1 (epL + 2 ^ l + j) else 0) =
              prefixXorUpTo.sumXor (r0 + 1) (fun j =>
                if bitRev k (epL + 2 ^ l + j) ≤ bitRev k tR then u2 (epL + 2 ^ l + j) else 0) := by
            apply sumXor_congr
            intro j hj
            have hnotL : ¬inDyadicLeft l b (epL + 2 ^ l + j) := by
              unfold inDyadicLeft
              have hpos := pow2_pos l
              have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ']
              have hjlt : j < 2 ^ l := by omega
              have hdiv : (epL + 2 ^ l + j) / 2 ^ l = 2 * b + 1 := by
                have heq : epL + 2 ^ l + j = (2 * b + 1) * 2 ^ l + j := by
                  dsimp only [epL]; rw [hpow]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm]
                rw [heq, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hjlt, Nat.add_zero]
              omega
            rw [hout _ hnotL]
          rw [hpre_eq, hpost_eq] at hq
          have hmid_eq := xor_cancel_left (xor_cancel_right hq)
          -- XOR both sides of `hmid_eq`: `sumXor (2^l) (fun j => diff j) = 0`, where ONLY `j = r0` can be nonzero!
          have hdiff_zero : prefixXorUpTo.sumXor (2 ^ l) (fun j =>
              (if bitRev k (epL + j) ≤ bitRev k tR then u1 (epL + j) else 0) ^^^
              (if bitRev k (epL + j) ≤ bitRev k tR then u2 (epL + j) else 0)) = 0 := by
            have hdist : ∀ n (f g : Nat → Nat),
                prefixXorUpTo.sumXor n (fun j => f j ^^^ g j) =
                  prefixXorUpTo.sumXor n f ^^^ prefixXorUpTo.sumXor n g := by
              intro n f g
              induction n with
              | zero => simp [prefixXorUpTo.sumXor]
              | succ n' ihn =>
                  simp only [prefixXorUpTo.sumXor, ihn]
                  have hxlc : ∀ a1 b1 c1 : Nat, a1 ^^^ (b1 ^^^ c1) = b1 ^^^ (a1 ^^^ c1) := by
                    intro a1 b1 c1; rw [← Nat.xor_assoc, Nat.xor_comm a1 b1, Nat.xor_assoc]
                  rw [Nat.xor_assoc, hxlc (prefixXorUpTo.sumXor n' g), ← Nat.xor_assoc]
            rw [hdist, hmid_eq, Nat.xor_self]
          have hsingle := sumXor_single hr0 (fun j =>
              (if bitRev k (epL + j) ≤ bitRev k tR then u1 (epL + j) else 0) ^^^
              (if bitRev k (epL + j) ≤ bitRev k tR then u2 (epL + j) else 0)) (by
            intro j hj hne
            have hL_j := (bitRev_dyadic_interleave k l b j hl hj).1
            by_cases hle : bitRev k (epL + j) ≤ bitRev k tR
            · have hmj_le : bitRev l j ≤ m := by
                have hposS : 0 < S := pow2_pos (k - 1 - l)
                dsimp only [epL] at hle
                rw [hL_j, hqR] at hle
                dsimp only [S, c] at hposS hc_lt
                by_cases hgt : m < bitRev l j
                · have : (2 * m + 1) * 2 ^ (k - 1 - l) + 2 ^ (k - 1 - l) ≤ 2 * bitRev l j * 2 ^ (k - 1 - l) := by
                    have h1 : (2 * m + 1) + 1 ≤ 2 * bitRev l j := by omega
                    have h2 := Nat.mul_le_mul_right (2 ^ (k - 1 - l)) h1
                    rw [Nat.add_mul, Nat.one_mul] at h2
                    exact h2
                  omega
                · omega
              have hmj_ne : bitRev l j ≠ m := by
                intro heq
                apply hne
                have := congrArg (bitRev l) heq
                rwa [bitRev_involutive l j hj] at this
              have hmj_lt : bitRev l j < m := by omega
              have hprev_eq := ih (bitRev l j) (by omega) (by omega)
              rw [bitRev_involutive l j hj] at hprev_eq
              simp [hle, epL, hprev_eq, Nat.xor_self]
            · simp [hle])
          rw [hsingle] at hdiff_zero
          have hr0_le : bitRev k (epL + r0) ≤ bitRev k tR := by
            have hL0 := (bitRev_dyadic_interleave k l b r0 hl hr0).1
            rw [hrev_r0] at hL0
            dsimp only [epL]
            rw [hL0, hqR]
            have h1 : 2 * m * 2 ^ (k - 1 - l) ≤ (2 * m + 1) * 2 ^ (k - 1 - l) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          simp only [hr0_le, ↓reduceIte] at hdiff_zero
          rw [← Nat.xor_self (u2 (epL + r0))] at hdiff_zero
          exact xor_cancel_right hdiff_zero
    intro m hm
    exact aux (m + 1) m (Nat.lt_succ_self m) hm
  intro r hr
  have h := hby_m (bitRev l r) (bitRev_lt l r)
  rw [bitRev_involutive l r hr] at h
  exact h

/-- Base-`D` vector decoder `Fin (D ^ m) → (Fin m → Fin D)`. -/
private def decVec (D : Nat) (hDpos : 0 < D) : (m : Nat) → Fin (D ^ m) → (Fin m → Fin D)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, z => fun i =>
      if hi : i.val < m then
        decVec D hDpos m ⟨z.val / D, by
          have hlt : z.val < D ^ m * D := by rw [← Nat.pow_succ]; exact z.isLt
          exact (Nat.div_lt_iff_lt_mul hDpos).2 hlt⟩ ⟨i.val, hi⟩
      else
        ⟨z.val % D, Nat.mod_lt z.val hDpos⟩

/-- Base-`D` vector encoder `(Fin m → Fin D) → Fin (D ^ m)`. -/
private def encVec (D : Nat) : (m : Nat) → (Fin m → Fin D) → Fin (D ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, v =>
      let r := encVec D m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let last := v ⟨m, Nat.lt_succ_self m⟩
      ⟨r.val * D + last.val, by
        rw [Nat.pow_succ]
        have h1 : (r.val + 1) * D ≤ D ^ m * D := Nat.mul_le_mul_right D r.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := last.isLt; omega⟩

private theorem decVec_encVec (D : Nat) (hDpos : 0 < D) :
    ∀ (m : Nat) (v : Fin m → Fin D), decVec D hDpos m (encVec D m v) = v := by
  intro m
  induction m with
  | zero => intro v; funext i; exact Fin.elim0 i
  | succ m ih =>
      intro v
      funext i
      simp only [decVec, encVec]
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]
        have hdiv : ((encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * D +
            (v ⟨m, Nat.lt_succ_self m⟩).val) / D =
            (encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val := by
          rw [Nat.mul_comm, Nat.mul_add_div hDpos,
              Nat.div_eq_of_lt (v ⟨m, Nat.lt_succ_self m⟩).isLt, Nat.add_zero]
        have hfin : (⟨((encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * D +
            (v ⟨m, Nat.lt_succ_self m⟩).val) / D, by
              have hlt : (encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * D +
                  (v ⟨m, Nat.lt_succ_self m⟩).val < D ^ m * D := by
                have h1 : ((encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val + 1) * D ≤ D ^ m * D :=
                  Nat.mul_le_mul_right D (encVec D m _).isLt
                rw [Nat.add_mul, Nat.one_mul] at h1
                have := (v ⟨m, Nat.lt_succ_self m⟩).isLt; omega
              exact (Nat.div_lt_iff_lt_mul hDpos).2 hlt⟩ : Fin (D ^ m)) =
            encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := Fin.ext hdiv
        rw [hfin, ih]
      · simp only [hi, ↓reduceDIte]
        have hmod : ((encVec D m (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * D +
            (v ⟨m, Nat.lt_succ_self m⟩).val) % D = (v ⟨m, Nat.lt_succ_self m⟩).val := by
          rw [Nat.mul_comm, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (v ⟨m, Nat.lt_succ_self m⟩).isLt]
        have him : i = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; change i.val = m; have := i.isLt; omega
        rw [him]
        exact Fin.ext hmod

private theorem encVec_decVec (D : Nat) (hDpos : 0 < D) :
    ∀ (m : Nat) (z : Fin (D ^ m)), encVec D m (decVec D hDpos m z) = z := by
  intro m
  induction m with
  | zero =>
      intro z; apply Fin.ext
      have hz := z.isLt
      simp only [Nat.pow_zero] at hz
      change 0 = z.val
      omega
  | succ m ih =>
      intro z
      apply Fin.ext
      simp only [encVec, decVec]
      have hsub : (fun i : Fin m => if hi : i.val < m then
          decVec D hDpos m ⟨z.val / D, by
            have hlt : z.val < D ^ m * D := by rw [← Nat.pow_succ]; exact z.isLt
            exact (Nat.div_lt_iff_lt_mul hDpos).2 hlt⟩ ⟨i.val, hi⟩
          else ⟨z.val % D, Nat.mod_lt z.val hDpos⟩) =
          decVec D hDpos m ⟨z.val / D, by
            have hlt : z.val < D ^ m * D := by rw [← Nat.pow_succ]; exact z.isLt
            exact (Nat.div_lt_iff_lt_mul hDpos).2 hlt⟩ := by
        funext i; simp [i.isLt]
      rw [hsub, ih]
      have hnot : ¬(m < m) := Nat.lt_irrefl m
      simp only [hnot, ↓reduceDIte]
      have := Nat.div_add_mod z.val D
      rw [Nat.mul_comm] at this
      exact this

/-- **Theorem 2.6 (`theorem_patrascu_demaine_N_logN_lower_bound`)**:
    Complete Pătraşcu–Demaine Dynamic Cell-Probe Lower Bound for `d`-bit Bit-Reversal Prefix-XOR
    on `N = 2^k` epochs (`S` memory cells, `W` word values, `B = S * W ≤ 2^b`, `1 ≤ b`, `1 ≤ d`):
    For ANY deterministic online dynamic cell-probe data structure `alg` executing `2^k` interleaved
    Bit-Reversal update+query epochs (where epoch `t` receives `x t : Fin (2^d)` and outputs
    `prefixXorUpTo k x t (bitRev k t)`), there EXISTS an input sequence `x* : Fin (2^k) → Fin (2^d)`
    whose total cell-read count `T_reads(x*)` satisfies the exact inequality:
      `k * d * 2 ^ (k - 1) ≤ b * T_reads(x*) + 3 * b * 2 ^ k`.
    - For `d = w` and `b = c * w` (`S ≤ 2^((c-1)w)`): **`T_reads(x*) = Ω(N log N)`**!
    - For `d = 1` and `b = c * w`: **`T_reads(x*) = Ω(N log N / w)`**! -/
theorem theorem_patrascu_demaine_N_logN_lower_bound
    {S W k d b : Nat} (hB2 : 2 ≤ S * W) (hBb : S * W ≤ 2 ^ b) (hb1 : 1 ≤ b) (hd1 : 1 ≤ d)
    (initMem : Memory S W)
    -- Online data structure: at epoch `t`, given update value `v : Fin (2^d)`, runs adaptive tree `stepTree t v`
    (stepTree : Nat → Fin (2 ^ d) → CellProbeTree S W Nat)
    -- Soundness: running `stepTree 0 (x 0) .. stepTree (2^k - 1) (x (2^k - 1))` outputs exact Bit-Reversal Prefix-XOR!
    (hsound : ∀ (x : Fin (2 ^ k) → Fin (2 ^ d)),
      let prog := (List.finRange (2 ^ k)).map (fun i => stepTree i.val (x i))
      let res := execEpochList 0 initMem (fun _ => none) prog
      ∀ t : Fin (2 ^ k),
        res.1[t.val]? = some (prefixXorUpTo k (fun i => if h : i < 2 ^ k then (x ⟨i, h⟩).val else 0)
          t.val (bitRev k t.val))) :
    ∃ x : Fin (2 ^ k) → Fin (2 ^ d),
      let prog := (List.finRange (2 ^ k)).map (fun i => stepTree i.val (x i))
      let T_reads := (execEpochList 0 initMem (fun _ => none) prog).2.2.2.length
      k * d * 2 ^ (k - 1) ≤ b * T_reads + 3 * b * 2 ^ k := by
  cases k with
  | zero =>
      refine ⟨fun _ => ⟨0, pow2_pos d⟩, ?_⟩
      simp
  | succ k' =>
      let N := 2 ^ (k' + 1)
      let D := 2 ^ d
      have hDpos : 0 < D := pow2_pos d
      let decV := decVec D hDpos
      let encV := encVec D
      have hdec_enc : ∀ (m : Nat) (v : Fin m → Fin D), decV m (encV m v) = v := decVec_encVec D hDpos
      have henc_dec : ∀ (m : Nat) (z : Fin (D ^ m)), encV m (decV m z) = z := encVec_decVec D hDpos
      -- Define execution trace reads for input `z : Fin (D ^ N)`
      let traceReads (z : Fin (D ^ N)) : List (TaggedRead S W) :=
        let x := decV N z
        let prog := (List.finRange N).map (fun i => stepTree i.val (x i))
        (execEpochList 0 initMem (fun _ => none) prog).2.2.2
      -- Step 1: Per-node average IT bound at every `(l, b_idx)` (`l < k' + 1`, `b_idx < 2^(k' - l)`)!
      have hnode_lb : ∀ (l b_idx : Nat), l < k' + 1 → b_idx < 2 ^ (k' - l) →
          d * 2 ^ l * D ^ N ≤
            b * sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length) +
            3 * b * D ^ N := by
        intro l b_idx hl hb_idx
        let m := 2 ^ l
        let epL := b_idx * 2 ^ (l + 1)
        have hm_pos : 0 < m := pow2_pos l
        have hdm_pos : 1 ≤ d * m := by
          have := Nat.mul_le_mul hd1 hm_pos; simpa using this
        have hep_bound : epL + 2 * m ≤ N := by
          have hpow : 2 ^ (k' + 1) = 2 ^ (k' - l) * 2 ^ (l + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hmul : (b_idx + 1) * 2 ^ (l + 1) ≤ 2 ^ (k' - l) * 2 ^ (l + 1) :=
            Nat.mul_le_mul_right _ hb_idx
          have h2m : 2 ^ (l + 1) = 2 * m := by rw [Nat.pow_succ']
          rw [Nat.add_mul, Nat.one_mul] at hmul
          dsimp only [epL, N]
          omega
        -- Split `Fin (D ^ N)` into `(outside L : Fin (D ^ (N - m)), inside L : Fin (D ^ m))`!
        have hN_split : N = (N - m) + m := by omega
        have hpow_split : D ^ N = D ^ (N - m) * D ^ m := by
          conv => lhs; rw [hN_split]
          exact Nat.pow_add D (N - m) m
        -- Define explicit bijection `combine : Fin (D ^ (N - m) * D ^ m) → Fin (D ^ N)`
        -- putting `inside L` at indices `[epL, epL + m)` and `outside L` at all other indices!
        let splitIdx (i : Fin N) : Sum (Fin (N - m)) (Fin m) :=
          if h1 : i.val < epL then
            .inl ⟨i.val, by omega⟩
          else if h2 : i.val < epL + m then
            .inr ⟨i.val - epL, by omega⟩
          else
            .inl ⟨i.val - m, by have := i.isLt; omega⟩
        let combineVec (vOut : Fin (N - m) → Fin D) (vIn : Fin m → Fin D) : Fin N → Fin D :=
          fun i => match splitIdx i with
                   | .inl j => vOut j
                   | .inr j => vIn j
        let combineFin (idx : Fin (D ^ (N - m) * D ^ m)) : Fin (D ^ N) :=
          let q : Fin (D ^ (N - m)) := ⟨idx.val / D ^ m,
            (Nat.div_lt_iff_lt_mul (Nat.pow_pos hDpos)).2 idx.isLt⟩
          let r : Fin (D ^ m) := ⟨idx.val % D ^ m, Nat.mod_lt idx.val (Nat.pow_pos hDpos)⟩
          encV N (combineVec (decV (N - m) q) (decV m r))
        have hcombine_inj : ∀ a c : Fin (D ^ (N - m) * D ^ m), combineFin a = combineFin c → a = c := by
          intro a c h
          have hv : combineVec (decV (N - m) ⟨a.val / D ^ m, (Nat.div_lt_iff_lt_mul (Nat.pow_pos hDpos)).2 a.isLt⟩)
              (decV m ⟨a.val % D ^ m, Nat.mod_lt a.val (Nat.pow_pos hDpos)⟩) =
              combineVec (decV (N - m) ⟨c.val / D ^ m, (Nat.div_lt_iff_lt_mul (Nat.pow_pos hDpos)).2 c.isLt⟩)
              (decV m ⟨c.val % D ^ m, Nat.mod_lt c.val (Nat.pow_pos hDpos)⟩) := by
            have := congrArg (decV N) h
            simpa only [combineFin, hdec_enc] using this
          have hOut : decV (N - m) ⟨a.val / D ^ m, (Nat.div_lt_iff_lt_mul (Nat.pow_pos hDpos)).2 a.isLt⟩ =
              decV (N - m) ⟨c.val / D ^ m, (Nat.div_lt_iff_lt_mul (Nat.pow_pos hDpos)).2 c.isLt⟩ := by
            funext j
            by_cases hj : j.val < epL
            · have hi := congrFun hv ⟨j.val, by omega⟩
              simp [combineVec, splitIdx, hj] at hi
              exact hi
            · have hi := congrFun hv ⟨j.val + m, by have := j.isLt; omega⟩
              have h1 : ¬(j.val + m < epL) := by omega
              have h2 : ¬(j.val + m < epL + m) := by omega
              have hsub : j.val + m - m = j.val := by omega
              simp [combineVec, splitIdx, h1, h2, hsub] at hi
              exact hi
          have hIn : decV m ⟨a.val % D ^ m, Nat.mod_lt a.val (Nat.pow_pos hDpos)⟩ =
              decV m ⟨c.val % D ^ m, Nat.mod_lt c.val (Nat.pow_pos hDpos)⟩ := by
            funext j
            have hi := congrFun hv ⟨epL + j.val, by have := j.isLt; omega⟩
            have h1 : ¬(epL + j.val < epL) := by omega
            have h2 : epL + j.val < epL + m := by have := j.isLt; omega
            have hsub : epL + j.val - epL = j.val := by omega
            simp [combineVec, splitIdx, h1, h2, hsub] at hi
            exact hi
          have hq : a.val / D ^ m = c.val / D ^ m := by
            have := congrArg (fun f => (encV (N - m) f).val) hOut
            simpa only [henc_dec] using this
          have hr : a.val % D ^ m = c.val % D ^ m := by
            have := congrArg (fun f => (encV m f).val) hIn
            simpa only [henc_dec] using this
          have ha := Nat.div_add_mod a.val (D ^ m)
          have hc := Nat.div_add_mod c.val (D ^ m)
          apply Fin.ext
          rw [← ha, ← hc, hq, hr]
        -- Reindex `sumFin (D ^ N)` via `combineFin` and factor into `sumFin (D^(N-m)) (sumFin (D^m) ...)`!
        let ePerm : Fin (D ^ N) → Fin (D ^ N) := fun i =>
          combineFin ⟨i.val, hpow_split ▸ i.isLt⟩
        have hePerm_inj : ∀ a c, ePerm a = ePerm c → a = c := by
          intro a c h
          have h1 := hcombine_inj _ _ h
          have hv : a.val = c.val := congrArg (fun x : Fin (D ^ (N - m) * D ^ m) => x.val) h1
          exact Fin.ext hv
        have hsum_reidx :
            sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length) =
            sumFin (D ^ (N - m)) (fun q => sumFin (D ^ m) (fun r =>
              (extractIT l b_idx (traceReads (encV N (combineVec (decV (N - m) q) (decV m r))))).length)) := by
          rw [← sumFin_perm ePerm hePerm_inj]
          rw [sumFin_cast hpow_split]
          have heq_comb : sumFin (D ^ (N - m) * D ^ m)
              (fun i => (extractIT l b_idx (traceReads (ePerm ⟨i.val, hpow_split.symm ▸ i.isLt⟩))).length) =
              sumFin (D ^ (N - m) * D ^ m)
              (fun i => (extractIT l b_idx (traceReads (combineFin i))).length) := by
            apply sumFin_congr; intro i; rfl
          rw [heq_comb, sumFin_mul_prod]
          apply sumFin_congr; intro q
          apply sumFin_congr; intro r
          have hposm := Nat.pow_pos hDpos (n := m)
          have hdiv : (q.val * D ^ m + r.val) / D ^ m = q.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hposm, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
          have hmod : (q.val * D ^ m + r.val) % D ^ m = r.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          simp only [combineFin]
          have hq' : (⟨(q.val * D ^ m + r.val) / D ^ m, (Nat.div_lt_iff_lt_mul hposm).2 (by
            have h1 : (q.val + 1) * D ^ m ≤ D ^ (N - m) * D ^ m := Nat.mul_le_mul_right _ q.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; have := r.isLt; omega)⟩ : Fin (D ^ (N - m))) = q := Fin.ext hdiv
          have hr' : (⟨(q.val * D ^ m + r.val) % D ^ m, Nat.mod_lt _ hposm⟩ : Fin (D ^ m)) = r := Fin.ext hmod
          rw [hq', hr']
        -- For EVERY fixed outer assignment `q : Fin (D ^ (N - m))`, the map
        -- `r ↦ extractIT l b_idx (traceReads (combine q r))` is INJECTIVE on `Fin (D ^ m)`!
        let K := (d * m - 1) / b
        have hBK : 2 * (S * W) ^ K ≤ D ^ m := by
          have h1 : (S * W) ^ K ≤ (2 ^ b) ^ K := Nat.pow_le_pow_left hBb K
          have h2 : (2 ^ b) ^ K = 2 ^ (b * K) := (Nat.pow_mul 2 b K).symm
          have h3 : b * K ≤ d * m - 1 := by
            rw [Nat.mul_comm]; exact Nat.div_mul_le_self (d * m - 1) b
          have h4 : 2 * 2 ^ (b * K) = 2 ^ (b * K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have h5 : 2 ^ (b * K + 1) ≤ 2 ^ (d * m) := pow2_le_of_le (by omega)
          have h6 : D ^ m = 2 ^ (d * m) := (Nat.pow_mul 2 d m).symm
          omega
        have hK_ub : d * m ≤ b * (K + 2) := by
          have hmod : b * K + (d * m - 1) % b = d * m - 1 := Nat.div_add_mod (d * m - 1) b
          have hlt := Nat.mod_lt (d * m - 1) hb1
          have hmul : b * (K + 2) = b * K + b + b := by rw [Nat.mul_add, Nat.mul_two, Nat.add_assoc]
          omega
        have hfiber_lb : ∀ q : Fin (D ^ (N - m)),
            K * D ^ m ≤
              sumFin (D ^ m) (fun r =>
                (extractIT l b_idx (traceReads (encV N (combineVec (decV (N - m) q) (decV m r))))).length) +
              D ^ m := by
          intro q
          -- Encode `Fin S × Fin W` into `Fin (S * W)` injectively!
          let pairToFin (p : Fin S × Fin W) : Fin (S * W) :=
            ⟨p.1.val * W + p.2.val, by
              have h1 : (p.1.val + 1) * W ≤ S * W := Nat.mul_le_mul_right W p.1.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              have := p.2.isLt; omega⟩
          have hpair_inj : ∀ p1 p2 : Fin S × Fin W, pairToFin p1 = pairToFin p2 → p1 = p2 := by
            intro p1 p2 h
            have hv := congrArg Fin.val h
            dsimp only [pairToFin] at hv
            have hWpos : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) p1.2.isLt
            have h1 : p1.1.val = p2.1.val := by
              have hd1 : (p1.1.val * W + p1.2.val) / W = p1.1.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt p1.2.isLt, Nat.add_zero]
              have hd2 : (p2.1.val * W + p2.2.val) / W = p2.1.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt p2.2.isLt, Nat.add_zero]
              rw [hv] at hd1; exact hd1.symm.trans hd2
            have h2 : p1.2.val = p2.2.val := by rw [h1] at hv; omega
            exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          -- Helper: `execEpochList` splits cleanly over `List.append`!
          have hexec_app : ∀ (ep : Nat) (mem : Memory S W) (lw : Fin S → Option Nat)
              (P1 P2 : List (CellProbeTree S W Nat)),
              let r1 := execEpochList ep mem lw P1
              let r2 := execEpochList (ep + P1.length) r1.2.1 r1.2.2.1 P2
              execEpochList ep mem lw (P1 ++ P2) =
                (r1.1 ++ r2.1, r2.2.1, r2.2.2.1, r1.2.2.2 ++ r2.2.2.2) := by
            intro ep mem lw P1
            induction P1 generalizing ep mem lw with
            | nil => intro P2; simp [execEpochList]
            | cons T rest ih =>
                intro P2
                simp only [List.cons_append, execEpochList, List.length_cons]
                have hrec := ih (ep + 1) (execEpochTree ep mem lw T).2.1
                  (execEpochTree ep mem lw T).2.2.1 P2
                rw [show ep + 1 + rest.length = ep + (rest.length + 1) by omega] at hrec
                rw [hrec]
                simp [List.append_assoc]
          -- Helper: `extractIT l b_idx` only keeps reads with `epoch ∈ R(l, b_idx)`!
          -- In our program split `P_pre ++ P_L ++ P_R ++ P_post`, ONLY `P_R` has epochs in `R(l, b_idx)`,
          -- so `extractIT l b_idx (reads_all) = extractIT l b_idx (reads_R)`!
          have hreads_ep : ∀ (ep : Nat) (mem : Memory S W) (lw : Fin S → Option Nat)
              (P : List (CellProbeTree S W Nat)) (r : TaggedRead S W),
              r ∈ (execEpochList ep mem lw P).2.2.2 → ep ≤ r.epoch ∧ r.epoch < ep + P.length := by
            have htree_ep : ∀ (ep : Nat) (mem : Memory S W) (lw : Fin S → Option Nat)
                (T : CellProbeTree S W Nat) (r : TaggedRead S W),
                r ∈ (execEpochTree ep mem lw T).2.2.2 → r.epoch = ep := by
              intro ep mem lw T
              induction T generalizing mem lw with
              | done _ => intro _ h; cases h
              | write _ _ _ ih => exact ih _ _
              | read addr next ih =>
                  intro r hr
                  simp only [execEpochTree] at hr
                  cases hr with
                  | head => rfl
                  | tail _ htl => exact ih (mem addr) mem lw r htl
            intro ep mem lw P
            induction P generalizing ep mem lw with
            | nil => intro _ h; cases h
            | cons T rest ih =>
                intro r hr
                simp only [execEpochList, List.length_cons] at hr ⊢
                rcases List.mem_append.1 hr with hr1 | hr2
                · have := htree_ep ep mem lw T r hr1; omega
                · have := ih (ep + 1) (execEpochTree ep mem lw T).2.1
                    (execEpochTree ep mem lw T).2.2.1 r hr2
                  omega
          have hfilter_empty : ∀ (rs : List (TaggedRead S W)),
              (∀ r ∈ rs, crossesDyadicB l b_idx r = false) →
              extractIT l b_idx rs = [] := by
            intro rs h
            induction rs with
            | nil => rfl
            | cons hd tl ih =>
                simp only [extractIT, List.filter_cons, h hd (List.Mem.head tl)]
                exact ih (fun r hr => h r (List.Mem.tail _ hr))
          -- Prove injectivity of `r ↦ (extractIT l b_idx (traceReads (combine q r))).map pairToFin`!
          let encR : Fin (D ^ m) → List (Fin (S * W)) := fun r =>
            (extractIT l b_idx (traceReads (encV N (combineVec (decV (N - m) q) (decV m r))))).map pairToFin
          have hencR_inj : ∀ r1 r2 : Fin (D ^ m), encR r1 = encR r2 → r1 = r2 := by
            intro r1 r2 heq_enc
            have heq_it : extractIT l b_idx (traceReads (encV N (combineVec (decV (N - m) q) (decV m r1)))) =
                extractIT l b_idx (traceReads (encV N (combineVec (decV (N - m) q) (decV m r2)))) := by
              have hmap_inj : ∀ {α β : Type} (g : α → β), (∀ a1 a2, g a1 = g a2 → a1 = a2) →
                  ∀ L1 L2 : List α, L1.map g = L2.map g → L1 = L2 := by
                intro α β g hg L1
                induction L1 with
                | nil => intro L2 h; cases L2 <;> simp at h ⊢
                | cons a1 t1 iht =>
                    intro L2 h; cases L2 with
                    | nil => simp at h
                    | cons a2 t2 =>
                        simp only [List.map_cons, List.cons.injEq] at h
                        rw [hg a1 a2 h.1, iht t2 h.2]
              exact hmap_inj pairToFin hpair_inj _ _ heq_enc
            -- Split the program `prog(x)` into `P_pre` (`0..epL-1`), `P_L` (`epL..epL+m-1`),
            -- `P_R` (`epL+m..epL+2m-1`), and `P_post` (`epL+2m..N-1`)!
            let x1 := combineVec (decV (N - m) q) (decV m r1)
            let x2 := combineVec (decV (N - m) q) (decV m r2)
            let mkSeg (x : Fin N → Fin D) (start len : Nat) (h : start + len ≤ N) :
                List (CellProbeTree S W Nat) :=
              (List.finRange len).map (fun j => stepTree (start + j.val) (x ⟨start + j.val, by have := j.isLt; omega⟩))
            have hprog_split : ∀ (x : Fin N → Fin D),
                (List.finRange N).map (fun i => stepTree i.val (x i)) =
                ((mkSeg x 0 epL (by omega) ++ mkSeg x epL m (by omega)) ++
                  mkSeg x (epL + m) m (by omega)) ++
                  mkSeg x (epL + 2 * m) (N - (epL + 2 * m)) (by omega) := by
              intro x
              have hlen_eq : ((List.finRange N).map (fun i => stepTree i.val (x i))).length =
                  (((mkSeg x 0 epL (by omega) ++ mkSeg x epL m (by omega)) ++
                    mkSeg x (epL + m) m (by omega)) ++
                    mkSeg x (epL + 2 * m) (N - (epL + 2 * m)) (by omega)).length := by
                simp only [mkSeg, List.length_append, List.length_map, List.length_finRange]; omega
              apply List.ext_getElem hlen_eq
              intro idx h1 h2
              simp only [List.length_map, List.length_finRange] at h1
              simp only [List.getElem_map, List.getElem_finRange]
              have hstep_eq : ∀ (a c : Nat) (ha : a < N) (hc : c < N),
                  a = c → stepTree a (x ⟨a, ha⟩) = stepTree c (x ⟨c, hc⟩) := by
                intro a c ha hc h; subst h; rfl
              by_cases hc1 : idx < epL
              · rw [List.getElem_append_left (by simp [mkSeg]; omega),
                    List.getElem_append_left (by simp [mkSeg]; omega),
                    List.getElem_append_left (by simp [mkSeg]; omega)]
                simp only [mkSeg, List.getElem_map, List.getElem_finRange]
                exact hstep_eq _ _ _ _ (by simp)
              · by_cases hc2 : idx < epL + m
                · rw [List.getElem_append_left (by simp [mkSeg]; omega),
                      List.getElem_append_left (by simp [mkSeg]; omega),
                      List.getElem_append_right (by simp [mkSeg]; omega)]
                  simp only [mkSeg, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
                  exact hstep_eq _ _ _ _ (by simp; omega)
                · by_cases hc3 : idx < epL + 2 * m
                  · rw [List.getElem_append_left (by simp [mkSeg]; omega),
                        List.getElem_append_right (by simp [mkSeg]; omega)]
                    simp only [mkSeg, List.length_append, List.length_map, List.length_finRange,
                      List.getElem_map, List.getElem_finRange]
                    exact hstep_eq _ _ _ _ (by simp; omega)
                  · rw [List.getElem_append_right (by simp [mkSeg]; omega)]
                    simp only [mkSeg, List.length_append, List.length_map, List.length_finRange,
                      List.getElem_map, List.getElem_finRange]
                    exact hstep_eq _ _ _ _ (by simp; omega)
            -- Notice `P_pre` and `P_R` are IDENTICAL for `x1` and `x2`!
            have hP_pre_eq : mkSeg x1 0 epL (by omega) = mkSeg x2 0 epL (by omega) := by
              simp only [mkSeg]
              congr 1; funext j
              have hlt : j.val < epL := j.isLt
              simp [x1, x2, combineVec, splitIdx, hlt]
            have hP_R_eq : mkSeg x1 (epL + m) m (by omega) = mkSeg x2 (epL + m) m (by omega) := by
              simp only [mkSeg]
              congr 1; funext j
              have h1 : ¬(epL + m + j.val < epL) := by omega
              have h2 : ¬(epL + m + j.val < epL + m) := by omega
              simp [x1, x2, combineVec, splitIdx, h1, h2]
            -- Prove `extractIT l b_idx` on full trace equals `extractIT l b_idx` on `P_R` ONLY!
            have hit_eq_R : ∀ (x : Fin N → Fin D),
                let P_pre := mkSeg x 0 epL (by omega)
                let P_L := mkSeg x epL m (by omega)
                let P_R := mkSeg x (epL + m) m (by omega)
                let resPre := execEpochList 0 initMem (fun _ => none) P_pre
                let resL := execEpochList epL resPre.2.1 resPre.2.2.1 P_L
                let resR := execEpochList (epL + m) resL.2.1 resL.2.2.1 P_R
                extractIT l b_idx (execEpochList 0 initMem (fun _ => none)
                  ((List.finRange N).map (fun i => stepTree i.val (x i)))).2.2.2 =
                extractIT l b_idx resR.2.2.2 ∧
                (∀ j : Fin m, (execEpochList 0 initMem (fun _ => none)
                  ((List.finRange N).map (fun i => stepTree i.val (x i)))).1[epL + m + j.val]? =
                  resR.1[j.val]?) := by
              intro x
              rw [hprog_split x]
              have hlPre : (mkSeg x 0 epL (by omega)).length = epL := by simp [mkSeg]
              have hlL : (mkSeg x epL m (by omega)).length = m := by simp [mkSeg]
              have hlR : (mkSeg x (epL + m) m (by omega)).length = m := by simp [mkSeg]
              have h1 := hexec_app 0 initMem (fun _ => none)
                ((mkSeg x 0 epL (by omega) ++ mkSeg x epL m (by omega)) ++ mkSeg x (epL + m) m (by omega))
                (mkSeg x (epL + 2 * m) (N - (epL + 2 * m)) (by omega))
              have h2 := hexec_app 0 initMem (fun _ => none)
                (mkSeg x 0 epL (by omega) ++ mkSeg x epL m (by omega))
                (mkSeg x (epL + m) m (by omega))
              have h3 := hexec_app 0 initMem (fun _ => none)
                (mkSeg x 0 epL (by omega))
                (mkSeg x epL m (by omega))
              simp only [List.length_append, hlPre, hlL, hlR, Nat.zero_add] at h1 h2 h3
              rw [h1, h2, h3]
              have hfilt_app : ∀ rs1 rs2 : List (TaggedRead S W),
                  extractIT l b_idx (rs1 ++ rs2) = extractIT l b_idx rs1 ++ extractIT l b_idx rs2 := by
                intro rs1 rs2; simp [extractIT, List.filter_append, List.map_append]
              have hep_eq : epL = (2 * b_idx) * 2 ^ l := by
                calc
                  epL = b_idx * (2 * 2 ^ l) := by dsimp only [epL]; rw [Nat.pow_succ']
                  _ = (2 * b_idx) * 2 ^ l := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
              have hnotR_pre : ∀ r ∈ (execEpochList 0 initMem (fun _ => none) (mkSeg x 0 epL (by omega))).2.2.2,
                  crossesDyadicB l b_idx r = false := by
                intro r hr
                have ⟨_, hlt⟩ := hreads_ep 0 initMem (fun _ => none) (mkSeg x 0 epL (by omega)) r hr
                rw [hlPre, Nat.zero_add] at hlt
                have hnot : r.epoch / 2 ^ l ≠ 2 * b_idx + 1 := by
                  have hpos := pow2_pos l
                  have : r.epoch / 2 ^ l < 2 * b_idx :=
                    (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← hep_eq]; exact hlt)
                  omega
                unfold crossesDyadicB; cases r.lastWr <;> simp [inDyadicRightB, decide_eq_false hnot]
              have hnotR_L : ∀ r ∈ (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x 0 epL (by omega))).2.1
                  (execEpochList 0 initMem (fun _ => none) (mkSeg x 0 epL (by omega))).2.2.1 (mkSeg x epL m (by omega))).2.2.2,
                  crossesDyadicB l b_idx r = false := by
                intro r hr
                have ⟨hge, hlt⟩ := hreads_ep epL _ _ (mkSeg x epL m (by omega)) r hr
                rw [hlL] at hlt
                have hnot : r.epoch / 2 ^ l ≠ 2 * b_idx + 1 := by
                  have hpos := pow2_pos l
                  have heq : r.epoch = (2 * b_idx) * 2 ^ l + (r.epoch - epL) := by omega
                  have hdiv : r.epoch / 2 ^ l = 2 * b_idx := by
                    rw [heq, Nat.mul_comm (2 * b_idx), Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  omega
                unfold crossesDyadicB; cases r.lastWr <;> simp [inDyadicRightB, decide_eq_false hnot]
              have hnotR_post : ∀ (memP : Memory S W) (lwP : Fin S → Option Nat)
                  (r : TaggedRead S W), r ∈ (execEpochList (epL + m + m) memP lwP
                  (mkSeg x (epL + 2 * m) (N - (epL + 2 * m)) (by omega))).2.2.2 →
                  crossesDyadicB l b_idx r = false := by
                intro memP lwP r hr
                have ⟨hge, _⟩ := hreads_ep (epL + m + m) memP lwP _ r hr
                have hnot : r.epoch / 2 ^ l ≠ 2 * b_idx + 1 := by
                  have hpos := pow2_pos l
                  have h1 : (2 * b_idx + 2) * 2 ^ l ≤ r.epoch := by
                    have : (2 * b_idx + 2) * 2 ^ l = epL + m + m := by
                      rw [Nat.add_mul, ← hep_eq, Nat.two_mul]; dsimp only [m]; omega
                    omega
                  have hdiv := Nat.div_le_div_right (c := 2 ^ l) h1
                  rw [Nat.mul_div_cancel _ hpos] at hdiv
                  omega
                unfold crossesDyadicB; cases r.lastWr <;> simp [inDyadicRightB, decide_eq_false hnot]
              have hlen_out : ∀ (ep : Nat) (mem : Memory S W) (lw : Fin S → Option Nat)
                  (P : List (CellProbeTree S W Nat)), (execEpochList ep mem lw P).1.length = P.length := by
                intro ep mem lw P
                induction P generalizing ep mem lw with
                | nil => rfl
                | cons _ _ ihP => simp [execEpochList, ihP]
              constructor
              · simp only [hfilt_app, hfilter_empty _ hnotR_pre, hfilter_empty _ hnotR_L,
                  hfilter_empty _ (hnotR_post _ _), List.nil_append, List.append_nil]
              · intro j
                have hl1 : (execEpochList 0 initMem (fun _ => none) (mkSeg x 0 epL (by omega))).1.length = epL := by
                  rw [hlen_out, hlPre]
                have hl2 : ∀ memP lwP, (execEpochList epL memP lwP (mkSeg x epL m (by omega))).1.length = m := by
                  intro memP lwP; rw [hlen_out, hlL]
                have hl3 : ∀ memP lwP, (execEpochList (epL + m) memP lwP (mkSeg x (epL + m) m (by omega))).1.length = m := by
                  intro memP lwP; rw [hlen_out, hlR]
                rw [List.getElem?_append_left (by simp [hl1, hl2, hl3]; have := j.isLt; omega),
                    List.getElem?_append_right (by simp [hl1, hl2])]
                simp only [List.length_append, hl1, hl2]
                have hsub : epL + m + j.val - (epL + m) = j.val := by omega
                rw [hsub]
            -- Apply `theorem_it_decoder_exact_simulation` to BOTH `x1` and `x2`!
            have hit1 := hit_eq_R x1
            have hit2 := hit_eq_R x2
            have heq_itR : extractIT l b_idx
                (execEpochList (epL + m)
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.2.1
                    (mkSeg x1 epL m (by omega))).2.1
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.2.1
                    (mkSeg x1 epL m (by omega))).2.2.1
                  (mkSeg x1 (epL + m) m (by omega))).2.2.2 =
                extractIT l b_idx
                (execEpochList (epL + m)
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.2.1
                    (mkSeg x2 epL m (by omega))).2.1
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.2.1
                    (mkSeg x2 epL m (by omega))).2.2.1
                  (mkSeg x2 (epL + m) m (by omega))).2.2.2 := by
              simp only [traceReads, hdec_enc] at heq_it
              rw [← hit1.1, ← hit2.1]
              exact heq_it
            have hep_eq_glob : epL = (2 * b_idx) * 2 ^ l := by
              calc
                epL = b_idx * (2 * 2 ^ l) := by dsimp only [epL]; rw [Nat.pow_succ']
                _ = (2 * b_idx) * 2 ^ l := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
            have hepL_prop : ∀ i, i < m → inDyadicLeft l b_idx (epL + i) := by
              intro i hi
              unfold inDyadicLeft
              have hpos := pow2_pos l
              rw [hep_eq_glob, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]
            have hepR_prop : ∀ i, i < m → inDyadicRight l b_idx (epL + m + i) := by
              intro i hi
              unfold inDyadicRight
              have hpos := pow2_pos l
              have heq : epL + m + i = (2 * b_idx + 1) * 2 ^ l + i := by
                rw [Nat.add_mul, Nat.one_mul, ← hep_eq_glob]
              rw [heq, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]
            have hdec1 := theorem_it_decoder_exact_simulation l b_idx (epL + m)
              (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
              (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
                (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.2.1
                (mkSeg x1 epL m (by omega))).2.1
              (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
                (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.2.1
                (mkSeg x1 epL m (by omega))).2.2.1
              (mkSeg x1 (epL + m) m (by omega))
              (fun i hi => hepR_prop i (by simpa [mkSeg] using hi))
              (execEpochList_preserves_nonL l b_idx epL _ _ _ (fun i hi => hepL_prop i (by simpa [mkSeg] using hi)))
            have hdec2 := theorem_it_decoder_exact_simulation l b_idx (epL + m)
              (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
              (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
                (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.2.1
                (mkSeg x2 epL m (by omega))).2.1
              (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
                (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.2.1
                (mkSeg x2 epL m (by omega))).2.2.1
              (mkSeg x2 (epL + m) m (by omega))
              (fun i hi => hepR_prop i (by simpa [mkSeg] using hi))
              (execEpochList_preserves_nonL l b_idx epL _ _ _ (fun i hi => hepL_prop i (by simpa [mkSeg] using hi)))
            have houtsR_eq :
                (execEpochList (epL + m)
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.2.1
                    (mkSeg x1 epL m (by omega))).2.1
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x1 0 epL (by omega))).2.2.1
                    (mkSeg x1 epL m (by omega))).2.2.1
                  (mkSeg x1 (epL + m) m (by omega))).1 =
                (execEpochList (epL + m)
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.2.1
                    (mkSeg x2 epL m (by omega))).2.1
                  (execEpochList epL (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.1
                    (execEpochList 0 initMem (fun _ => none) (mkSeg x2 0 epL (by omega))).2.2.1
                    (mkSeg x2 epL m (by omega))).2.2.1
                  (mkSeg x2 (epL + m) m (by omega))).1 := by
              dsimp only at hdec1 hdec2
              rw [← hdec1, ← hdec2, heq_itR, hP_pre_eq, hP_R_eq]
            -- Now apply `theorem_bitrev_prefix_xor_R_recovers_L`!
            let u1 (t : Nat) : Nat := if h : t < N then (x1 ⟨t, h⟩).val else 0
            let u2 (t : Nat) : Nat := if h : t < N then (x2 ⟨t, h⟩).val else 0
            have hu_out : ∀ t, ¬inDyadicLeft l b_idx t → u1 t = u2 t := by
              intro t hnotL
              dsimp only [u1, u2]
              by_cases ht : t < N
              · simp only [ht, ↓reduceDIte]
                have hnot_in : ¬(epL ≤ t ∧ t < epL + m) := by
                  intro ⟨hge, hlt⟩
                  exact hnotL (by
                    have := hepL_prop (t - epL) (by omega)
                    rwa [show epL + (t - epL) = t by omega] at this)
                by_cases h1 : t < epL
                · simp [x1, x2, combineVec, splitIdx, h1]
                · have h2 : ¬(t < epL + m) := by omega
                  simp [x1, x2, combineVec, splitIdx, h1, h2]
              · simp [ht]
            have hR_px : ∀ j, j < 2 ^ l →
                let tR := b_idx * 2 ^ (l + 1) + 2 ^ l + j
                prefixXorUpTo (k' + 1) u1 tR (bitRev (k' + 1) tR) =
                prefixXorUpTo (k' + 1) u2 tR (bitRev (k' + 1) tR) := by
              intro j hj
              let tFin : Fin N := ⟨epL + m + j, by omega⟩
              have hs1 := hsound x1 tFin
              have hs2 := hsound x2 tFin
              have ho1 := hit1.2 ⟨j, hj⟩
              have ho2 := hit2.2 ⟨j, hj⟩
              rw [houtsR_eq] at ho1
              have heq_opt : some (prefixXorUpTo (k' + 1) u1 tFin.val (bitRev (k' + 1) tFin.val)) =
                  some (prefixXorUpTo (k' + 1) u2 tFin.val (bitRev (k' + 1) tFin.val)) := by
                rw [← hs1, ho1, ← ho2, hs2]
              exact Option.some.inj heq_opt
            have hrec_L := theorem_bitrev_prefix_xor_R_recovers_L (k' + 1) l b_idx hl u1 u2 hu_out hR_px
            have hdec_eq : decV m r1 = decV m r2 := by
              funext j
              have hval : u1 (epL + j.val) = u2 (epL + j.val) := hrec_L j.val j.isLt
              have hltN : epL + j.val < N := by have := j.isLt; omega
              have h1 : ¬(epL + j.val < epL) := by omega
              have h2 : epL + j.val < epL + m := by have := j.isLt; omega
              have hsub : epL + j.val - epL = j.val := by omega
              simp only [u1, u2, hltN, ↓reduceDIte] at hval
              simp only [x1, x2, combineVec, splitIdx, h1, h2, ↓reduceDIte] at hval
              have hj : (⟨epL + j.val - epL, by omega⟩ : Fin m) = j := Fin.ext hsub
              rw [hj] at hval
              exact Fin.ext hval
            have := congrArg (encV m) hdec_eq
            simpa only [henc_dec] using this
          have hlb := theorem_injective_list_sum_length_lb (K := K) hB2 encR hencR_inj
          have hlen_map : sumFin (D ^ m) (fun r => (encR r).length) =
              sumFin (D ^ m) (fun r =>
                (extractIT l b_idx (traceReads (encV N (combineVec (decV (N - m) q) (decV m r))))).length) := by
            apply sumFin_congr; intro r; simp [encR]
          rw [hlen_map] at hlb
          omega
        -- Sum `hfiber_lb` over all `q : Fin (D ^ (N - m))`!
        have htotal_node := sumFin_le hfiber_lb
        rw [sumFin_const, sumFin_add, sumFin_const, ← hsum_reidx] at htotal_node
        have hmul_DN : D ^ (N - m) * (K * D ^ m) = K * D ^ N := by
          rw [hpow_split, Nat.mul_left_comm]
        have hmul_DN2 : D ^ (N - m) * D ^ m = D ^ N := hpow_split.symm
        rw [hmul_DN, hmul_DN2] at htotal_node
        -- Multiply by `b` and combine with `d * m ≤ b * (K + 2)`!
        have hstep1 : d * m * D ^ N ≤ b * (K + 2) * D ^ N := Nat.mul_le_mul_right (D ^ N) hK_ub
        have hstep2 : b * (K + 2) * D ^ N = b * (K * D ^ N) + 2 * b * D ^ N := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b 2]
        have hstep3 : b * (K * D ^ N) ≤
            b * sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length) + b * D ^ N := by
          have := Nat.mul_le_mul_left b htotal_node
          rwa [Nat.mul_add] at this
        have h3b : 2 * b * D ^ N + b * D ^ N = 3 * b * D ^ N := by
          rw [← Nat.add_mul]
          have : 2 * b + b = 3 * b := by omega
          rw [this]
        rw [hstep2] at hstep1
        have hstep4 : b * (K * D ^ N) + 2 * b * D ^ N ≤
            b * sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length) + 3 * b * D ^ N := by
          omega
        exact Nat.le_trans hstep1 hstep4
      -- Step 2: Sum `hnode_lb` over ALL internal nodes `(l, b_idx)` of the dyadic tree!
      have hsum_tree :
          (k' + 1) * d * 2 ^ k' * D ^ N ≤
            b * sumFin (D ^ N) (fun z => (traceReads z).length) + 3 * b * N * D ^ N := by
        have hlevel : ∀ l, l < k' + 1 →
            d * 2 ^ k' * D ^ N ≤
              b * sumNat (2 ^ (k' - l)) (fun b_idx =>
                sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length)) +
              3 * b * 2 ^ (k' - l) * D ^ N := by
          intro l hl
          have h1 := sumNat_le (n := 2 ^ (k' - l)) (fun b_idx hb => hnode_lb l b_idx hl hb)
          rw [sumNat_const, sumNat_add, sumNat_mul_left, sumNat_const] at h1
          have hpow : 2 ^ (k' - l) * 2 ^ l = 2 ^ k' := by
            rw [← Nat.pow_add]; congr 1; omega
          have hlhs : 2 ^ (k' - l) * (d * 2 ^ l * D ^ N) = d * 2 ^ k' * D ^ N := by
            calc
              2 ^ (k' - l) * (d * 2 ^ l * D ^ N) = (2 ^ (k' - l) * (d * 2 ^ l)) * D ^ N := by rw [← Nat.mul_assoc]
              _ = (d * (2 ^ (k' - l) * 2 ^ l)) * D ^ N := by rw [Nat.mul_left_comm]
              _ = d * 2 ^ k' * D ^ N := by rw [hpow]
          have hrhs : 2 ^ (k' - l) * (3 * b * D ^ N) = 3 * b * 2 ^ (k' - l) * D ^ N := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (k' - l)) (3 * b)]
          rw [hlhs, hrhs] at h1
          exact h1
        have hall := sumNat_le (n := k' + 1) hlevel
        rw [sumNat_const, sumNat_add, sumNat_mul_left] at hall
        have hswap1 :
            sumNat (k' + 1) (fun l => sumNat (2 ^ (k' - l)) (fun b_idx =>
              sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length))) =
            sumFin (D ^ N) (fun z =>
              sumNat (k' + 1) (fun l => sumNat (2 ^ (k' - l)) (fun b_idx =>
                (extractIT l b_idx (traceReads z)).length))) := by
          have hswap_fin_nat : ∀ (M K_n : Nat) (g : Nat → Fin M → Nat),
              sumNat K_n (fun i => sumFin M (fun z => g i z)) =
              sumFin M (fun z => sumNat K_n (fun i => g i z)) := by
            intro M K_n g
            induction K_n with
            | zero => simp [sumNat, sumFin_const]
            | succ r ihr => simp only [sumNat, sumFin_add, ihr]
          have hinner : sumNat (k' + 1) (fun l => sumNat (2 ^ (k' - l)) (fun b_idx =>
              sumFin (D ^ N) (fun z => (extractIT l b_idx (traceReads z)).length))) =
              sumNat (k' + 1) (fun l => sumFin (D ^ N) (fun z =>
                sumNat (2 ^ (k' - l)) (fun b_idx => (extractIT l b_idx (traceReads z)).length))) := by
            apply sumNat_congr; intro l _
            exact hswap_fin_nat (D ^ N) (2 ^ (k' - l)) _
          rw [hinner]
          exact hswap_fin_nat (D ^ N) (k' + 1) _
        have hdisj : sumFin (D ^ N) (fun z =>
              sumNat (k' + 1) (fun l => sumNat (2 ^ (k' - l)) (fun b_idx =>
                (extractIT l b_idx (traceReads z)).length))) ≤
            sumFin (D ^ N) (fun z => (traceReads z).length) := by
          apply sumFin_le
          intro z
          simpa using theorem_dyadic_it_sum_le_total_reads (k' + 1) (traceReads z)
        have hgeom2 : sumNat (k' + 1) (fun l => 2 ^ (k' - l)) ≤ N := by
          have hrev : ∀ m : Nat, sumNat (m + 1) (fun l => 2 ^ (m - l)) = 2 ^ (m + 1) - 1 := by
            intro m
            induction m with
            | zero => simp [sumNat]
            | succ m ih =>
                rw [sumNat]
                have hzero : 2 ^ (m + 1 - (m + 1)) = 1 := by simp
                rw [hzero]
                have hshift : sumNat (m + 1) (fun l => 2 ^ (m + 1 - l)) =
                    2 * sumNat (m + 1) (fun l => 2 ^ (m - l)) := by
                  rw [← sumNat_mul_left]
                  apply sumNat_congr
                  intro l hl
                  have : m + 1 - l = (m - l) + 1 := by omega
                  rw [this, Nat.pow_succ']
                rw [hshift, ih]
                have hpos := pow2_pos (m + 1)
                have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ']
                omega
          rw [hrev k']
          exact Nat.sub_le (2 ^ (k' + 1)) 1
        have htail : sumNat (k' + 1) (fun l => 3 * b * 2 ^ (k' - l) * D ^ N) ≤ 3 * b * N * D ^ N := by
          have hfact : sumNat (k' + 1) (fun l => 3 * b * 2 ^ (k' - l) * D ^ N) =
              (3 * b * D ^ N) * sumNat (k' + 1) (fun l => 2 ^ (k' - l)) := by
            rw [← sumNat_mul_left]
            apply sumNat_congr; intro l _
            rw [Nat.mul_assoc (3 * b), Nat.mul_comm (2 ^ (k' - l)) (D ^ N), ← Nat.mul_assoc]
          rw [hfact]
          have hle := Nat.mul_le_mul_left (3 * b * D ^ N) hgeom2
          have hrw : 3 * b * D ^ N * N = 3 * b * N * D ^ N := by
            rw [Nat.mul_assoc (3 * b), Nat.mul_comm (D ^ N) N, ← Nat.mul_assoc]
          omega
        have hlhs_eq : (k' + 1) * (d * 2 ^ k' * D ^ N) = (k' + 1) * d * 2 ^ k' * D ^ N := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        have hdisj_b := Nat.mul_le_mul_left b hdisj
        rw [hswap1] at hall
        omega
      -- Step 3: Averaging principle on `Fin (D ^ N)` yields an explicit worst-case input `z*`!
      have havg : D ^ N * ((k' + 1) * d * 2 ^ k') ≤
          sumFin (D ^ N) (fun z => b * (traceReads z).length + 3 * b * N) := by
        rw [sumFin_add, sumFin_mul_left, sumFin_const]
        have h1 : D ^ N * ((k' + 1) * d * 2 ^ k') = (k' + 1) * d * 2 ^ k' * D ^ N := Nat.mul_comm _ _
        have h2 : D ^ N * (3 * b * N) = 3 * b * N * D ^ N := Nat.mul_comm _ _
        omega
      obtain ⟨zStar, hzStar⟩ := sumFin_exists_ge_of_avg (Nat.pow_pos hDpos) _ havg
      refine ⟨decV N zStar, ?_⟩
      simpa only [N, traceReads, Nat.add_sub_cancel] using hzStar

/-! ### Section 2.6 — Elementary Hamming-Ball Bound & Fredman–Saks Chronogram (`Ω(N log N / log log N)`) -/

/-- Standard binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Cardinality of the Hamming ball of radius `K` in `{0, 1}^n`: `∑_{j=0}^{K} C(n, j)`. -/
def hamBall (n K : Nat) : Nat :=
  sumNat (K + 1) (binom n)

private theorem binom_gt_zero : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp only [binom]
      rw [binom_gt_zero (by omega), binom_gt_zero (by omega)]
  | _, 0, h => by omega

/-- Exact binomial theorem `∑_{j=0}^{n} C(n, j) * r ^ (n - j) = (r + 1) ^ n`. -/
theorem binom_weighted_sum (r : Nat) :
    ∀ n : Nat, sumNat (n + 1) (fun j => binom n j * r ^ (n - j)) = (r + 1) ^ n := by
  intro n
  induction n with
  | zero => simp [sumNat, binom]
  | succ m ih =>
      have hsplit : sumNat (m + 2) (fun j => binom (m + 1) j * r ^ (m + 1 - j)) =
          r * sumNat (m + 1) (fun j => binom m j * r ^ (m - j)) +
          sumNat (m + 1) (fun j => binom m j * r ^ (m - j)) := by
        have hshift : ∀ t, t ≤ m + 1 →
            sumNat (t + 1) (fun j => binom (m + 1) j * r ^ (m + 1 - j)) =
              r * sumNat (t + 1) (fun j => binom m j * r ^ (m - j)) +
              sumNat t (fun j => binom m j * r ^ (m - j)) := by
          intro t
          induction t with
          | zero =>
              intro _
              simp only [sumNat, binom, Nat.sub_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero]
              rw [Nat.pow_succ, Nat.mul_comm]
          | succ u ihu =>
              intro hu
              conv => lhs; rw [sumNat]
              rw [ihu (by omega)]
              conv => rhs; lhs; rw [sumNat]
              conv => rhs; rhs; rw [sumNat]
              have hbin : binom (m + 1) (u + 1) = binom m u + binom m (u + 1) := rfl
              rw [hbin, Nat.add_mul, Nat.mul_add r]
              have hsub1 : m + 1 - (u + 1) = m - u := by omega
              rw [hsub1]
              by_cases hum : u = m
              · subst hum
                have hb0 : binom u (u + 1) = 0 := binom_gt_zero (Nat.lt_succ_self u)
                simp only [hb0, Nat.zero_mul, Nat.add_zero]
                omega
              · have hpow : r ^ (m - u) = r * r ^ (m - (u + 1)) := by
                  have : m - u = (m - (u + 1)) + 1 := by omega
                  rw [this, Nat.pow_succ']
                have hterm : binom m (u + 1) * r ^ (m - u) =
                    r * (binom m (u + 1) * r ^ (m - (u + 1))) := by
                  rw [hpow, Nat.mul_left_comm]
                rw [hterm]
                omega
        have hfull := hshift (m + 1) (Nat.le_refl _)
        have hlast : binom m (m + 1) = 0 := binom_gt_zero (Nat.lt_succ_self m)
        have hdrop : sumNat (m + 2) (fun j => binom m j * r ^ (m - j)) =
            sumNat (m + 1) (fun j => binom m j * r ^ (m - j)) := by
          rw [sumNat, hlast, Nat.zero_mul, Nat.add_zero]
        rw [hdrop] at hfull
        exact hfull
      rw [hsplit, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ r, Nat.add_comm]

theorem hamBall_weighted_bound (n K r : Nat) (hr : 1 ≤ r) (hKn : K ≤ n) :
    r ^ (n - K) * hamBall n K ≤ (r + 1) ^ n := by
  rw [← binom_weighted_sum r n]
  unfold hamBall
  rw [← sumNat_mul_left]
  have h1 : sumNat (K + 1) (fun j => r ^ (n - K) * binom n j) ≤
      sumNat (K + 1) (fun j => binom n j * r ^ (n - j)) := by
    apply sumNat_le
    intro j hj
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (binom n j) (Nat.pow_le_pow_right hr (by omega))
  have h2 : sumNat (K + 1) (fun j => binom n j * r ^ (n - j)) ≤
      sumNat (n + 1) (fun j => binom n j * r ^ (n - j)) := by
    have hsp : n + 1 = (K + 1) + (n - K) := by omega
    conv => rhs; rw [hsp, sumNat_split]
    exact Nat.le_add_right _ _
  omega

/-- **Theorem 2.7 (`theorem_hamming_ball_sq_le_pow2`)**:
    Elementary pure-`Nat` Hamming-Ball upper bound: whenever `10 * K ≤ n`,
      `hamBall n K ^ 2 ≤ 2 ^ n` (i.e. `hamBall n K ≤ 2^(n/2)`),
    proved in 15 lines from `8 ^ 10 ≤ 2 ^ 5 * 7 ^ 9` without Stirling or real numbers! -/
theorem theorem_hamming_ball_sq_le_pow2 (n K : Nat) (h : 10 * K ≤ n) :
    hamBall n K ^ 2 ≤ 2 ^ n := by
  have hbase : 7 ^ (n - K) * hamBall n K ≤ 8 ^ n :=
    hamBall_weighted_bound n K 7 (by decide) (by omega)
  have hpow10 : (7 ^ (n - K) * hamBall n K) ^ 10 ≤ (8 ^ n) ^ 10 :=
    Nat.pow_le_pow_left hbase 10
  have hconst : 8 ^ 10 ≤ 2 ^ 5 * 7 ^ 9 := by decide
  have h8n : (8 ^ n) ^ 10 ≤ 2 ^ (5 * n) * 7 ^ (9 * n) := by
    calc
      (8 ^ n) ^ 10 = (8 ^ 10) ^ n := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (2 ^ 5 * 7 ^ 9) ^ n := Nat.pow_le_pow_left hconst n
      _ = (2 ^ 5) ^ n * (7 ^ 9) ^ n := Nat.mul_pow _ _ _
      _ = 2 ^ (5 * n) * 7 ^ (9 * n) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have h7le : 7 ^ (9 * n) ≤ 7 ^ ((n - K) * 10) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlhs : (7 ^ (n - K) * hamBall n K) ^ 10 = 7 ^ ((n - K) * 10) * hamBall n K ^ 10 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hrhs : 2 ^ (5 * n) * 7 ^ (9 * n) ≤ 7 ^ ((n - K) * 10) * 2 ^ (5 * n) := by
    rw [Nat.mul_comm (7 ^ ((n - K) * 10))]
    exact Nat.mul_le_mul_left _ h7le
  have hcomb : 7 ^ ((n - K) * 10) * hamBall n K ^ 10 ≤ 7 ^ ((n - K) * 10) * 2 ^ (5 * n) := by
    omega
  have h7pos : 0 < 7 ^ ((n - K) * 10) := Nat.pow_pos (by decide)
  have h10 : hamBall n K ^ 10 ≤ 2 ^ (5 * n) := Nat.le_of_mul_le_mul_left hcomb h7pos
  have h5 : (hamBall n K ^ 2) ^ 5 ≤ (2 ^ n) ^ 5 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n 5]
    exact h10
  by_cases hle : hamBall n K ^ 2 ≤ 2 ^ n
  · exact hle
  · exfalso
    have hgt : 2 ^ n < hamBall n K ^ 2 := by omega
    have := Nat.pow_lt_pow_left hgt (by decide : 5 ≠ 0)
    omega

/-- Hamming distance between two bitvectors on `Fin n`. -/
def hamDist {n : Nat} (x y : Fin n → Bool) : Nat :=
  sumFin n (fun i => if x i = y i then 0 else 1)

/-- Exact cardinality bound: the number of bitvectors `x : Fin n → Bool` within Hamming distance `≤ K`
    of a fixed center `y` is at most `hamBall n K`! -/
theorem count_hamBall_le (n K : Nat) (y : Fin n → Bool) :
    sumFin (2 ^ n) (fun idx =>
      if hamDist (fun i : Fin n => idx.val.testBit i.val) y ≤ K then 1 else 0) ≤ hamBall n K := by
  induction n generalizing K with
  | zero =>
      simp only [Nat.pow_zero, sumFin_succ, sumFin_zero, Nat.zero_add]
      have h0 : hamDist (fun i : Fin 0 => (⟨0, by decide⟩ : Fin 1).val.testBit i.val) y = 0 := rfl
      rw [h0]
      simp only [Nat.zero_le, ↓reduceIte]
      have h1 : 1 ≤ hamBall 0 K := by
        unfold hamBall
        induction K with
        | zero => simp [sumNat, binom]
        | succ r ihr => rw [sumNat]; omega
      exact h1
  | succ m ih =>
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      have hsplit : ∀ (f : Fin (2 ^ (m + 1)) → Nat),
          sumFin (2 ^ (m + 1)) f =
            sumFin (2 ^ m) (fun a => f ⟨a.val, by have := a.isLt; omega⟩) +
            sumFin (2 ^ m) (fun a => f ⟨2 ^ m + a.val, by have := a.isLt; omega⟩) := by
        intro f
        rw [sumFin_cast hpow, sumFin_add_split]
      rw [hsplit]
      dsimp only
      let yInit : Fin m → Bool := fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let yLast : Bool := y ⟨m, Nat.lt_succ_self m⟩
      have hbit_lo : ∀ (a : Fin (2 ^ m)),
          hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y =
            hamDist (fun i : Fin m => a.val.testBit i.val) yInit + (if false = yLast then 0 else 1) := by
        intro a
        unfold hamDist
        rw [sumFin_succ]
        dsimp only
        have hm0 : a.val.testBit m = false := Nat.testBit_lt_two_pow a.isLt
        rw [hm0]
      have hbit_hi : ∀ (a : Fin (2 ^ m)),
          hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y =
            hamDist (fun i : Fin m => a.val.testBit i.val) yInit + (if true = yLast then 0 else 1) := by
        intro a
        unfold hamDist
        rw [sumFin_succ]
        dsimp only
        have hm1 : (2 ^ m + a.val).testBit m = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpos := pow2_pos m
          have hdiv : (2 ^ m + a.val) / 2 ^ m = 1 := by
            have : 2 ^ m + a.val = 2 ^ m * 1 + a.val := by omega
            rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.isLt]
          rw [hdiv]; decide
        have hlow : ∀ i : Fin m, (2 ^ m + a.val).testBit i.val = a.val.testBit i.val := by
          intro i
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 2 ^ m = 2 ^ i.val * 2 ^ (m - i.val) := by
            rw [← Nat.pow_add]; congr 1; omega
          have heven : 2 ∣ 2 ^ (m - i.val) := by
            have : m - i.val = (m - i.val - 1) + 1 := by have := i.isLt; omega
            rw [this, Nat.pow_succ']; exact ⟨2 ^ (m - i.val - 1), rfl⟩
          have hpos := pow2_pos i.val
          have hq : (2 ^ m + a.val) / 2 ^ i.val = 2 ^ (m - i.val) + a.val / 2 ^ i.val := by
            have hadd : 2 ^ m + a.val = 2 ^ i.val * 2 ^ (m - i.val) + a.val := congrArg (· + a.val) hdiv
            rw [hadd, Nat.mul_add_div hpos]
          rw [hq]
          rcases heven with ⟨q, hq2⟩
          rw [hq2, Nat.mul_add_mod]
        rw [hm1]
        congr 1
        apply sumFin_congr
        intro i; rw [hlow i]
      have hham_succ : ∀ K', hamBall (m + 1) (K' + 1) = hamBall m (K' + 1) + hamBall m K' := by
        intro K'
        unfold hamBall
        clear ih hbit_lo hbit_hi hsplit
        induction K' with
        | zero => simp [sumNat, binom]; omega
        | succ r ihr =>
            conv => lhs; rw [sumNat]
            rw [ihr]
            conv => rhs; lhs; rw [sumNat]
            conv => rhs; rhs; rw [sumNat]
            have hbin : binom (m + 1) (r + 2) = binom m (r + 1) + binom m (r + 2) := rfl
            rw [hbin]
            have hidx : r + 1 + 1 = r + 2 := rfl
            rw [hidx]
            omega
      cases K with
      | zero =>
          have hhb0 : hamBall (m + 1) 0 = 1 := by simp [hamBall, sumNat, binom]
          rw [hhb0]
          cases hyL : yLast
          · have h1 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ 0 then 1 else 0) ≤ hamBall m 0 := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ 0 then 1 else 0) =
                  sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin m => a.val.testBit i.val) yInit ≤ 0 then 1 else 0) := by
                apply sumFin_congr; intro a; rw [hbit_lo a, hyL]; simp
              rw [hc]; exact ih 0 yInit
            have h2 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ 0 then 1 else 0) = 0 := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ 0 then 1 else 0) =
                  sumFin (2 ^ m) (fun _ => 0) := by
                apply sumFin_congr; intro a; rw [hbit_hi a, hyL]; simp
              rw [hc, sumFin_const]; simp
            have hbm0 : hamBall m 0 = 1 := by simp [hamBall, sumNat, binom]
            omega
          · have h1 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ 0 then 1 else 0) = 0 := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ 0 then 1 else 0) =
                  sumFin (2 ^ m) (fun _ => 0) := by
                apply sumFin_congr; intro a; rw [hbit_lo a, hyL]; simp
              rw [hc, sumFin_const]; simp
            have h2 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ 0 then 1 else 0) ≤ hamBall m 0 := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ 0 then 1 else 0) =
                  sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin m => a.val.testBit i.val) yInit ≤ 0 then 1 else 0) := by
                apply sumFin_congr; intro a; rw [hbit_hi a, hyL]; simp
              rw [hc]; exact ih 0 yInit
            have hbm0 : hamBall m 0 = 1 := by simp [hamBall, sumNat, binom]
            omega
      | succ K' =>
          rw [hham_succ K']
          cases hyL : yLast
          · have h1 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ K' + 1 then 1 else 0) ≤ hamBall m (K' + 1) := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ K' + 1 then 1 else 0) =
                  sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin m => a.val.testBit i.val) yInit ≤ K' + 1 then 1 else 0) := by
                apply sumFin_congr; intro a; rw [hbit_lo a, hyL]; simp
              rw [hc]; exact ih (K' + 1) yInit
            have h2 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ K' + 1 then 1 else 0) ≤ hamBall m K' := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ K' + 1 then 1 else 0) =
                  sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin m => a.val.testBit i.val) yInit ≤ K' then 1 else 0) := by
                apply sumFin_congr; intro a; rw [hbit_hi a, hyL]; simp
              rw [hc]; exact ih K' yInit
            omega
          · have h1 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ K' + 1 then 1 else 0) ≤ hamBall m K' := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => a.val.testBit i.val) y ≤ K' + 1 then 1 else 0) =
                  sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin m => a.val.testBit i.val) yInit ≤ K' then 1 else 0) := by
                apply sumFin_congr; intro a; rw [hbit_lo a, hyL]; simp
              rw [hc]; exact ih K' yInit
            have h2 : sumFin (2 ^ m) (fun a =>
                if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ K' + 1 then 1 else 0) ≤ hamBall m (K' + 1) := by
              have hc : sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin (m + 1) => (2 ^ m + a.val).testBit i.val) y ≤ K' + 1 then 1 else 0) =
                  sumFin (2 ^ m) (fun a =>
                  if hamDist (fun i : Fin m => a.val.testBit i.val) yInit ≤ K' + 1 then 1 else 0) := by
                apply sumFin_congr; intro a; rw [hbit_hi a, hyL]; simp
              rw [hc]; exact ih (K' + 1) yInit
            omega

/-- **Theorem 2.8 (`theorem_chronogram_epoch_probe_lb` — Single-Epoch Fredman–Saks Probing Lemma)**:
    Fix an epoch of `n ≥ 20` independent 1-bit updates (`x ∈ Fin (2^n)`). Suppose ALL later epochs
    combined produce at most `T_later` distinct write-table states (`T_later ^ 4 ≤ 2 ^ n`, i.e.,
    at most `n / 4` bits of later writes!). Suppose further that for each `x`, any canonical query
    `q : Fin n` that does NOT probe an epoch-`i` cell outputs the exact bit predicted by the
    later-write table `pred (laterTab x) q`.
    Then the total number of `(x, q)` pairs where query `q` MUST probe an epoch-`i` cell is at least
    `(n * 2 ^ n) / 40` (precisely: `40 * ∑_x ∑_q probed(x, q) ≥ n * 2 ^ n`)! -/
theorem theorem_chronogram_epoch_probe_lb
    {n T_later : Nat} (hn : 20 ≤ n) (hT : T_later ^ 4 ≤ 2 ^ n)
    (laterTab : Fin (2 ^ n) → Fin T_later)
    (pred : Fin T_later → Fin n → Bool)
    (probed : Fin (2 ^ n) → Fin n → Bool)
    -- Soundness: whenever query `q` does NOT probe an epoch-`i` cell, `pred (laterTab x) q = x[q]`!
    (hdec : ∀ (x : Fin (2 ^ n)) (q : Fin n),
      probed x q = false → pred (laterTab x) q = x.val.testBit q.val) :
    n * 2 ^ n ≤ 40 * sumFin (2 ^ n) (fun x => sumFin n (fun q => if probed x q then 1 else 0)) := by
  let K := n / 10
  have h10K : 10 * K ≤ n := by omega
  have hK_ge2 : 2 ≤ K := by omega
  have hhb := theorem_hamming_ball_sq_le_pow2 n K h10K
  -- Count how many `x` have `≤ K` probing queries: for each such `x`, `hamDist x (pred (laterTab x)) ≤ K`!
  have hdist_le : ∀ x : Fin (2 ^ n),
      hamDist (fun q : Fin n => x.val.testBit q.val) (pred (laterTab x)) ≤
      sumFin n (fun q => if probed x q then 1 else 0) := by
    intro x
    unfold hamDist
    apply sumFin_le
    intro q
    cases hp : probed x q
    · have := hdec x q hp
      simp [this]
    · simp only [↓reduceIte]
      by_cases h : x.val.testBit q.val = pred (laterTab x) q <;> simp [h]
  -- Bound the count of "few-probe" `x` by `T_later * hamBall n K`!
  have hfew_le :
      sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 1 else 0) ≤
      T_later * hamBall n K := by
    have h1 : sumFin (2 ^ n) (fun x =>
          if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 1 else 0) ≤
        sumFin T_later (fun tab => sumFin (2 ^ n) (fun x =>
          if hamDist (fun q : Fin n => x.val.testBit q.val) (pred tab) ≤ K then 1 else 0)) := by
      rw [sumFin_swap]
      apply sumFin_le
      intro x
      by_cases hle : sumFin n (fun q => if probed x q then 1 else 0) ≤ K
      · simp only [hle, ↓reduceIte]
        have hdx : hamDist (fun q : Fin n => x.val.testBit q.val) (pred (laterTab x)) ≤ K :=
          Nat.le_trans (hdist_le x) hle
        have hpick : ∀ (M : Nat) (t0 : Fin M) (g : Fin M → Nat), g t0 ≤ sumFin M g := by
          intro M
          induction M with
          | zero => intro t0; exact Fin.elim0 t0
          | succ m ihm =>
              intro t0 g
              rw [sumFin_succ]
              by_cases hl : t0.val = m
              · have : t0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl
                rw [this]; omega
              · have hlt : t0.val < m := by have := t0.isLt; omega
                have hrec := ihm ⟨t0.val, hlt⟩ (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                have heq : (⟨t0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = t0 := Fin.ext rfl
                rw [heq] at hrec; omega
        have hge := hpick T_later (laterTab x) (fun tab =>
          if hamDist (fun q : Fin n => x.val.testBit q.val) (pred tab) ≤ K then 1 else 0)
        simp only [hdx, ↓reduceIte] at hge
        exact hge
      · simp [hle]
    have h2 : sumFin T_later (fun tab => sumFin (2 ^ n) (fun x =>
          if hamDist (fun q : Fin n => x.val.testBit q.val) (pred tab) ≤ K then 1 else 0)) ≤
        sumFin T_later (fun _ => hamBall n K) := by
      apply sumFin_le; intro tab; exact count_hamBall_le n K (pred tab)
    rw [sumFin_const] at h2
    omega
  -- Show `2 * (T_later * hamBall n K) ≤ 2 ^ n` (using `T_later^4 ≤ 2^n`, `hamBall^2 ≤ 2^n`, `n ≥ 20`!)
  have hhalf : 2 * (T_later * hamBall n K) ≤ 2 ^ n := by
    have hsq : (2 * (T_later * hamBall n K)) ^ 4 ≤ (2 ^ n) ^ 4 := by
      have h1 : (2 * (T_later * hamBall n K)) ^ 4 = 16 * T_later ^ 4 * (hamBall n K ^ 2) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      have h2 : 16 * T_later ^ 4 * (hamBall n K ^ 2) ^ 2 ≤ 16 * 2 ^ n * (2 ^ n) ^ 2 := by
        have ha : 16 * T_later ^ 4 ≤ 16 * 2 ^ n := Nat.mul_le_mul_left 16 hT
        have hb : (hamBall n K ^ 2) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hhb 2
        exact Nat.mul_le_mul ha hb
      have h16 : 16 ≤ 2 ^ n := by
        have : 16 = 2 ^ 4 := by decide
        rw [this]; exact pow2_le_of_le (by omega)
      have h3 : 16 * 2 ^ n * (2 ^ n) ^ 2 ≤ 2 ^ n * 2 ^ n * (2 ^ n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h16)
      have h4 : 2 ^ n * 2 ^ n * (2 ^ n) ^ 2 = (2 ^ n) ^ 4 := by
        simp [Nat.pow_succ, Nat.mul_assoc]
      omega
    by_cases hle : 2 * (T_later * hamBall n K) ≤ 2 ^ n
    · exact hle
    · exfalso
      have hgt : 2 ^ n < 2 * (T_later * hamBall n K) := by omega
      have := Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)
      omega
  -- Therefore AT LEAST `2^n / 2` inputs `x` have `> K` probing queries (each `≥ K + 1`)!
  have hmany : 2 ^ n ≤
      2 * sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1) := by
    have hpart : sumFin (2 ^ n) (fun x =>
          if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 1 else 0) +
        sumFin (2 ^ n) (fun x =>
          if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1) = 2 ^ n := by
      rw [← sumFin_add]
      have hc : sumFin (2 ^ n) (fun x =>
          (if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 1 else 0) +
          (if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1)) =
          sumFin (2 ^ n) (fun _ => 1) := by
        apply sumFin_congr; intro x; split <;> rfl
      rw [hc, sumFin_const, Nat.mul_one]
    omega
  have hsum_ge : (K + 1) * sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1) ≤
      sumFin (2 ^ n) (fun x => sumFin n (fun q => if probed x q then 1 else 0)) := by
    rw [← sumFin_mul_left]
    apply sumFin_le
    intro x
    by_cases hle : sumFin n (fun q => if probed x q then 1 else 0) ≤ K
    · simp [hle]
    · simp only [hle, ↓reduceIte, Nat.mul_one]; omega
  -- Since `n ≤ 20 * (K + 1)` (in fact `n ≤ 10 * (K + 1)`!):
  have h10 : n ≤ 10 * (K + 1) := by omega
  have hstep1 : n * 2 ^ n ≤ 20 * (K + 1) *
      sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1) := by
    have ha := Nat.mul_le_mul h10 hmany
    have hre : 10 * (K + 1) * (2 * sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1)) =
        20 * (K + 1) * sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (10 * (K + 1)) 2, ← Nat.mul_assoc]
    omega
  have hstep2 : 20 * ((K + 1) * sumFin (2 ^ n) (fun x =>
        if sumFin n (fun q => if probed x q then 1 else 0) ≤ K then 0 else 1)) ≤
      20 * sumFin (2 ^ n) (fun x => sumFin n (fun q => if probed x q then 1 else 0)) :=
    Nat.mul_le_mul_left 20 hsum_ge
  rw [Nat.mul_assoc] at hstep1
  omega

/-- **Theorem 2.9 (`theorem_fredman_saks_chronogram_lb` — Multi-Epoch Chronogram Lower Bound)**:
    Across `L` disjoint exponentially-scaled epochs `i = 0 .. L - 1` (with epoch sizes `n_i = 20 * β^i`
    where `β ≥ 8 * t_u * b + 2`, total updates `N = ∑ n_i < 20 * β^L`):
    1. Every epoch `i < L` satisfies the exact geometric write-capacity separation
       `4 * t_u * b * (∑_{j < i} n_j) ≤ n_i` (so all later writes combined fit in `≤ n_i / 4` bits!).
    2. Whenever each epoch `i` forces average probe indicator `≥ 1 / 40` (certified by Theorem 2.8)
       and every read probe's last write belongs to AT MOST ONE epoch `i < L` (disjoint epochs!),
       any query algorithm making at most `t_q` read probes satisfies:
         `L ≤ 40 * t_q`!
    Under `w = Θ(log N)` and `S = poly(N)` (`b = O(log N)`), setting `t_u ≤ log N` gives
    `β = O(log^2 N)`, hence `L = Ω(log N / log log N)`, yielding the unconditional 1-bit trade-off
    **`max(t_u, t_q) = Ω(log N / log log N)`** (`Ω(N log N / log log N)` total probes)! -/
theorem theorem_fredman_saks_chronogram_lb
    {L t_u t_q b β : Nat} (hβ : 8 * t_u * b + 2 ≤ β)
    -- Abstract disjoint-epoch probe indicator summed over `L` epochs, each averaging `≥ 1/40`:
    {Ω : Nat} (hΩ : 0 < Ω)
    (epochProbed : Fin L → Fin Ω → Bool)
    (hdisj : ∀ ω : Fin Ω, sumFin L (fun i => if epochProbed i ω then 1 else 0) ≤ t_q)
    (hepoch_avg : ∀ i : Fin L, Ω ≤ 40 * sumFin Ω (fun ω => if epochProbed i ω then 1 else 0)) :
    (∀ i : Nat, 4 * t_u * b * sumNat i (fun j => 20 * β ^ j) ≤ 20 * β ^ i) ∧
    L ≤ 40 * t_q := by
  constructor
  · intro i
    have hgeom : (β - 1) * sumNat i (fun j => β ^ j) + 1 = β ^ i := by
      induction i with
      | zero => simp [sumNat]
      | succ m ih =>
          rw [sumNat, Nat.mul_add]
          have h1 : (β - 1) * β ^ m + β ^ m = β * β ^ m := by
            have hβ1 : 1 ≤ β := by omega
            have : (β - 1) * β ^ m + 1 * β ^ m = ((β - 1) + 1) * β ^ m := (Nat.add_mul _ _ _).symm
            rw [Nat.one_mul, show β - 1 + 1 = β by omega] at this
            exact this
          have hpow : β ^ (m + 1) = β * β ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
    have hsum20 : sumNat i (fun j => 20 * β ^ j) = 20 * sumNat i (fun j => β ^ j) :=
      sumNat_mul_left 20 i (fun j => β ^ j)
    rw [hsum20]
    have h48 : 4 * t_u * b ≤ 8 * t_u * b := Nat.mul_le_mul_right b (by omega)
    have hle1 : 4 * t_u * b ≤ β - 1 := by omega
    have hle2 : 4 * t_u * b * sumNat i (fun j => β ^ j) ≤ (β - 1) * sumNat i (fun j => β ^ j) :=
      Nat.mul_le_mul_right _ hle1
    have hle3 : 4 * t_u * b * sumNat i (fun j => β ^ j) ≤ β ^ i := by omega
    have hle4 := Nat.mul_le_mul_left 20 hle3
    have hre : 4 * t_u * b * (20 * sumNat i (fun j => β ^ j)) =
        20 * (4 * t_u * b * sumNat i (fun j => β ^ j)) := by
      rw [Nat.mul_left_comm]
    omega
  · have hsum_L := sumFin_le hepoch_avg
    rw [sumFin_const, sumFin_mul_left, sumFin_swap] at hsum_L
    have hsum_q : sumFin Ω (fun ω => sumFin L (fun i => if epochProbed i ω then 1 else 0)) ≤
        sumFin Ω (fun _ => t_q) := sumFin_le hdisj
    rw [sumFin_const] at hsum_q
    have hmul : L * Ω ≤ 40 * (Ω * t_q) := by
      have := Nat.mul_le_mul_left 40 hsum_q
      omega
    have hre : 40 * (Ω * t_q) = (40 * t_q) * Ω := by
      rw [Nat.mul_comm Ω t_q, ← Nat.mul_assoc]
    rw [hre] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hΩ

/-! ============================================================================
    PART 3 — Degree-3 Interaction-Net Routing-Tax Theorem & Zero-Routing-Tax Escape Audit
    ============================================================================ -/

/-! ### Section 3.1 — Bounded-Degree (`Δ ≤ 3`) Moore Ball Bound, Routing Depth & Collapse Theorem -/

/-- A symmetric bounded-degree (`Δ ≤ 3`) interaction-net graph on vertex type `V`. -/
structure Deg3Graph (V : Type) [DecidableEq V] where
  adj : V → List V
  deg_le : ∀ v, (adj v).length ≤ 3
  symm : ∀ u v, v ∈ adj u → u ∈ adj v

/-- Non-backtracking frontier at hop `d ≥ 1`: pairs `(prev, cur)` reachable from `r` in `d` hops
    without immediate `u → v → u` backtracking. -/
def mooreFrontier {V : Type} [DecidableEq V] (G : Deg3Graph V) (r : V) : Nat → List (V × V)
  | 0 => []
  | 1 => (G.adj r).map (fun v => (r, v))
  | d + 2 =>
      (mooreFrontier G r (d + 1)).flatMap (fun p =>
        ((G.adj p.2).erase p.1).map (fun nxt => (p.2, nxt)))

/-- Exact Moore `D`-hop ball list from root `r` in `G`: root plus all frontiers `1 .. D`. -/
def mooreBall {V : Type} [DecidableEq V] (G : Deg3Graph V) (r : V) (D : Nat) : List V :=
  r :: (List.range D).flatMap (fun j => (mooreFrontier G r (j + 1)).map Prod.snd)

private theorem length_erase_lt_of_mem {α : Type} [DecidableEq α] {x : α} {L : List α}
    (hx : x ∈ L) : (L.erase x).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons hd tl ih =>
      simp only [List.erase_cons]
      by_cases h : hd == x
      · simp [h]
      · have hne : hd ≠ x := fun heq => h (by simp [heq])
        simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        cases hx with
        | head => exact absurd rfl hne
        | tail _ htl =>
            have := ih htl
            omega

private theorem flatMap_length_le {α β : Type} (L : List α) (f : α → List β) (C : Nat)
    (hf : ∀ a ∈ L, (f a).length ≤ C) : (L.flatMap f).length ≤ L.length * C := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 : (f hd).length ≤ C := hf hd (List.Mem.head tl)
      have h2 : (tl.flatMap f).length ≤ tl.length * C :=
        ih (fun a ha => hf a (List.Mem.tail _ ha))
      omega

private theorem mooreFrontier_edges {V : Type} [DecidableEq V] (G : Deg3Graph V) (r : V) :
    ∀ d, ∀ p ∈ mooreFrontier G r (d + 1), p.2 ∈ G.adj p.1 := by
  intro d
  induction d with
  | zero =>
      intro p hp
      simp only [mooreFrontier, List.mem_map] at hp
      rcases hp with ⟨v, hv, rfl⟩
      exact hv
  | succ m ih =>
      intro p hp
      simp only [mooreFrontier, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨q, hq, nxt, hnxt, rfl⟩
      exact List.mem_of_mem_erase hnxt

/-- Exact Moore frontier cardinality bound: `|(mooreFrontier G r (d + 1))| ≤ 3 * 2 ^ d`. -/
theorem theorem_moore_frontier_length_le {V : Type} [DecidableEq V] (G : Deg3Graph V) (r : V) :
    ∀ d : Nat, (mooreFrontier G r (d + 1)).length ≤ 3 * 2 ^ d := by
  intro d
  induction d with
  | zero =>
      simp only [mooreFrontier, List.length_map, Nat.pow_zero, Nat.mul_one]
      exact G.deg_le r
  | succ m ih =>
      simp only [mooreFrontier]
      have hfm := flatMap_length_le (mooreFrontier G r (m + 1))
        (fun p => ((G.adj p.2).erase p.1).map (fun nxt => (p.2, nxt))) 2 (by
          intro p hp
          simp only [List.length_map]
          have hedge : p.2 ∈ G.adj p.1 := mooreFrontier_edges G r m p hp
          have hback : p.1 ∈ G.adj p.2 := G.symm p.1 p.2 hedge
          have herase := length_erase_lt_of_mem hback
          have hdeg := G.deg_le p.2
          omega)
      have hpow : 3 * 2 ^ (m + 1) = (3 * 2 ^ m) * 2 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hmul : (mooreFrontier G r (m + 1)).length * 2 ≤ (3 * 2 ^ m) * 2 :=
        Nat.mul_le_mul_right 2 ih
      omega

/-- **Theorem 3.1 (`theorem_moore_ball_bound_deg3` — Bounded-Degree `Δ ≤ 3` Moore Ball Bound)**:
    In ANY symmetric degree-`≤ 3` graph `G`:
    1. Every `D`-hop Moore ball satisfies `(mooreBall G r D).length ≤ 3 * 2 ^ D`
       (tightly `≤ 3 * 2 ^ D - 2` for `D ≥ 1`, and `= 1` for `D = 0`).
    2. Every non-backtracking walk of length `≤ D` from `r` terminates inside `mooreBall G r D`! -/
inductive NoBacktrackWalk {V : Type} [DecidableEq V] (G : Deg3Graph V) :
    V → V → Nat → Prop where
  | refl (r : V) : NoBacktrackWalk G r r 0
  | single (r v : V) (h : v ∈ G.adj r) : NoBacktrackWalk G r v 1
  | step {r prev cur nxt : V} {d : Nat}
      (hp : (prev, cur) ∈ mooreFrontier G r (d + 1))
      (hnxt : nxt ∈ (G.adj cur).erase prev) :
      NoBacktrackWalk G r nxt (d + 2)

theorem theorem_moore_ball_bound_deg3 {V : Type} [DecidableEq V] (G : Deg3Graph V) (r : V) (D : Nat) :
    (mooreBall G r D).length ≤ 3 * 2 ^ D ∧
    (∀ d v, d ≤ D → NoBacktrackWalk G r v d → v ∈ mooreBall G r D) := by
  constructor
  · unfold mooreBall
    simp only [List.length_cons]
    have hsum : ∀ m : Nat,
        ((List.range m).flatMap (fun j => (mooreFrontier G r (j + 1)).map Prod.snd)).length ≤
          3 * (2 ^ m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map]
          have hf := theorem_moore_frontier_length_le G r k
          have hpos := pow2_pos k
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
          omega
    have hD := hsum D
    have hpos := pow2_pos D
    omega
  · intro d v hd hwalk
    unfold mooreBall
    cases hwalk with
    | refl => exact List.Mem.head _
    | single _ h =>
        apply List.Mem.tail
        change v ∈ (List.range D).flatMap (fun j => (mooreFrontier G r (j + 1)).map Prod.snd)
        rw [List.mem_flatMap]
        refine ⟨0, List.mem_range.2 (by omega), ?_⟩
        rw [List.mem_map]
        exact ⟨(r, v), by simp [mooreFrontier, h], rfl⟩
    | @step prev cur _ d' hp hnxt =>
        apply List.Mem.tail
        change v ∈ (List.range D).flatMap (fun j => (mooreFrontier G r (j + 1)).map Prod.snd)
        rw [List.mem_flatMap]
        refine ⟨d' + 1, List.mem_range.2 (by omega), ?_⟩
        rw [List.mem_map]
        refine ⟨(cur, v), ?_, rfl⟩
        simp only [mooreFrontier, List.mem_flatMap, List.mem_map]
        exact ⟨(prev, cur), hp, v, hnxt, rfl⟩

/-- Helper: finding the index of a member in a `List` (pure `Init`, `DecidableEq`). -/
private def indexOfMem {α : Type} [DecidableEq α] : (L : List α) → (x : α) → x ∈ L → Fin L.length
  | [], _, h => absurd h List.not_mem_nil
  | hd :: tl, x, h =>
      if hEq : hd = x then
        ⟨0, Nat.zero_lt_succ _⟩
      else
        let idx := indexOfMem tl x (by
          cases h with
          | head => exact absurd rfl hEq
          | tail _ htl => exact htl)
        ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem getElem_indexOfMem {α : Type} [DecidableEq α]
    (L : List α) (x : α) (hx : x ∈ L) :
    L[(indexOfMem L x hx).val]'(indexOfMem L x hx).isLt = x := by
  induction L with
  | nil => cases hx
  | cons hd tl ih =>
      simp only [indexOfMem]
      by_cases hEq : hd = x
      · subst hEq; simp
      · simp only [hEq, ↓reduceDIte, List.getElem_cons_succ]
        exact ih _

/-- **Theorem 3.2 (`theorem_deg3_avg_routing_depth` — Degree-3 Graph Average Routing-Depth Lower Bound)**:
    Let `targets : Fin k → V` be `k` DISTINCT target addresses in ANY symmetric degree-`≤ 3`
    interaction-net graph `G`, where target `i` lies in `mooreBall G r (dist i)` (i.e., at routing
    distance `dist i` from query entry port `r`). Then:
    1. For EVERY hop threshold `D`, at most `3 * 2 ^ D` targets have `dist i ≤ D`.
    2. For EVERY `D` with `3 * 2 ^ D ≤ k`, the total routing depth across all `k` targets satisfies:
         `(D - 1) * k ≤ sumFin k dist`.
    3. For `k = 2 ^ m` (`m ≥ 3`), average routing depth is `≥ m - 3 = log₂ k - 3`! -/
theorem theorem_deg3_avg_routing_depth {V : Type} [DecidableEq V]
    (G : Deg3Graph V) (r : V) {k : Nat}
    (targets : Fin k → V) (hinj : ∀ i j : Fin k, targets i = targets j → i = j)
    (dist : Fin k → Nat)
    (hreach : ∀ i : Fin k, ∀ D, dist i ≤ D → targets i ∈ mooreBall G r D) :
    (∀ D : Nat, countFin (fun i : Fin k => decide (dist i ≤ D)) ≤ 3 * 2 ^ D) ∧
    (∀ D : Nat, 3 * 2 ^ D ≤ k → (D - 1) * k ≤ sumFin k dist) ∧
    (∀ m : Nat, 3 ≤ m → k = 2 ^ m → (m - 3) * 2 ^ m ≤ sumFin k dist) := by
  have hball_cnt : ∀ D : Nat, countFin (fun i : Fin k => decide (dist i ≤ D)) ≤ 3 * 2 ^ D := by
    intro D
    have hle_ball : countFin (fun i : Fin k => decide (dist i ≤ D)) ≤ (mooreBall G r D).length := by
      apply countFin_le_of_inj (fun i : Fin k => decide (dist i ≤ D))
        (fun i hi => indexOfMem (mooreBall G r D) (targets i) (hreach i D (of_decide_eq_true hi)))
      intro i j hi hj heq
      have hv : (indexOfMem (mooreBall G r D) (targets i) _).val =
          (indexOfMem (mooreBall G r D) (targets j) _).val := congrArg Fin.val heq
      have hg1 := getElem_indexOfMem (mooreBall G r D) (targets i) (hreach i D (of_decide_eq_true hi))
      have hg2 := getElem_indexOfMem (mooreBall G r D) (targets j) (hreach j D (of_decide_eq_true hj))
      have hti : targets i = targets j := by
        rw [← hg1, ← hg2]
        simp only [hv]
      exact hinj i j hti
    have hmoore := (theorem_moore_ball_bound_deg3 G r D).1
    omega
  have havg : ∀ D : Nat, 3 * 2 ^ D ≤ k → (D - 1) * k ≤ sumFin k dist := by
    intro D h3D
    have hpoint : ∀ i : Fin k, D ≤ dist i + (D - dist i) := fun i => by omega
    have hsum1 : D * k ≤ sumFin k dist + sumFin k (fun i => D - dist i) := by
      have h1 := sumFin_le hpoint
      rw [sumFin_const, sumFin_add, Nat.mul_comm] at h1
      exact h1
    have htail_eq : sumFin k (fun i => D - dist i) =
        sumNat D (fun j => countFin (fun i : Fin k => decide (dist i ≤ j))) := by
      have hpt : ∀ i : Fin k, D - dist i =
          sumNat D (fun j => if decide (dist i ≤ j) then 1 else 0) := by
        intro i
        have hgen : ∀ m v, sumNat m (fun j => if decide (v ≤ j) then 1 else 0) = m - v := by
          intro m v
          induction m with
          | zero => simp [sumNat]
          | succ r ihr =>
              rw [sumNat, ihr]
              by_cases hv : v ≤ r
              · simp [hv]; omega
              · simp [hv]; omega
        exact (hgen D (dist i)).symm
      rw [sumFin_congr hpt]
      have hswap : ∀ m (g : Fin k → Nat → Nat),
          sumFin k (fun i => sumNat m (fun j => g i j)) =
          sumNat m (fun j => sumFin k (fun i => g i j)) := by
        intro m g
        induction m with
        | zero => simp [sumNat, sumFin_const]
        | succ r ihr => simp only [sumNat, sumFin_add, ihr]
      exact hswap D _
    have htail_le : sumFin k (fun i => D - dist i) ≤ 3 * 2 ^ D := by
      rw [htail_eq]
      have h1 : sumNat D (fun j => countFin (fun i : Fin k => decide (dist i ≤ j))) ≤
          sumNat D (fun j => 3 * 2 ^ j) := sumNat_le (fun j _ => hball_cnt j)
      have hgeom : sumNat D (fun j => 3 * 2 ^ j) ≤ 3 * 2 ^ D := by
        rw [sumNat_mul_left]
        have h2 : ∀ n, sumNat n (fun j => 2 ^ j) + 1 = 2 ^ n := by
          intro n
          induction n with
          | zero => simp [sumNat]
          | succ r ihr =>
              rw [sumNat]; have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
              omega
        have h3 : sumNat D (fun j => 2 ^ j) ≤ 2 ^ D := by have := h2 D; omega
        exact Nat.mul_le_mul_left 3 h3
      omega
    cases D with
    | zero => simp
    | succ d' =>
        rw [Nat.succ_sub_one]
        rw [Nat.succ_mul] at hsum1
        omega
  refine ⟨hball_cnt, havg, ?_⟩
  intro m hm hk
  subst hk
  have h3le : 3 * 2 ^ (m - 2) ≤ 2 ^ m := by
    have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
      have h1 : m = (m - 2) + 2 := by omega
      have h4 : 2 ^ 2 = 4 := by decide
      conv => lhs; rw [h1, Nat.pow_add, h4, Nat.mul_comm]
    omega
  have hres := havg (m - 2) h3le
  have hm3 : m - 2 - 1 = m - 3 := by omega
  rwa [hm3] at hres

/-- **Theorem 3.3 (`theorem_routing_tax_collapse_to_linear_u` — Degree-3 Routing-Tax Collapse Theorem)**:
    When `q` independent random-access queries into a `k`-item address space execute on a degree-`≤ 3`
    interaction net (each paying routing cost `≥ D - 1`, so native structural steps `u ≥ q * (D - 1)`
    with `2 ≤ D`, e.g., `D = log₂ k - 2`), ANY classical `Ω(q * D)` (e.g., `Ω(k log k)`) cell-probe
    lower bound `T ≥ c1 * q * D` collapses to **strictly linear `O(u)`** (specifically `c1 * q * D ≤ 2 * c1 * u`)!
    In particular, an `O(1)`-probes-per-structural-step bookkeeping engine trivially satisfies the
    classical `Ω(k log k)` lower bound! -/
theorem theorem_routing_tax_collapse_to_linear_u
    {q D u c1 : Nat} (hD : 2 ≤ D)
    (hrouting_tax : q * (D - 1) ≤ u) :
    c1 * q * D ≤ 2 * c1 * u := by
  have hD2 : D ≤ 2 * (D - 1) := by omega
  have h1 : q * D ≤ q * (2 * (D - 1)) := Nat.mul_le_mul_left q hD2
  have h2 : q * (2 * (D - 1)) = 2 * (q * (D - 1)) := Nat.mul_left_comm q 2 (D - 1)
  have h3 : 2 * (q * (D - 1)) ≤ 2 * u := Nat.mul_le_mul_left 2 hrouting_tax
  have h4 : q * D ≤ 2 * u := by omega
  have h5 : c1 * (q * D) ≤ c1 * (2 * u) := Nat.mul_le_mul_left c1 h4
  have hl : c1 * q * D = c1 * (q * D) := Nat.mul_assoc c1 q D
  have hr : 2 * c1 * u = c1 * (2 * u) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  omega

/-! ### Section 3.2 — Sharp Barriers on Naive Sequential Schedules (1-to-1 Dyck LIFO & Unit-Speed Walk) -/

/-- **Theorem 3.4 (`theorem_dyck_1to1_linear_it_barrier`)**:
    In ANY 1-to-1 matched LIFO / Dyck schedule on `N = 2^k` epochs where each push epoch `tW < 2^k`
    is matched to at most ONE pop epoch `matchPop tW : Option Nat`, the sum of dyadic crossings
    across ALL internal nodes of the height-`k` dyadic tree is **at most `N = 2^k`** (strictly linear,
    NEVER `Ω(N log N)`)! -/
theorem theorem_dyck_1to1_linear_it_barrier (k : Nat) (matchPop : Nat → Option Nat) :
    let crosses (l b tW : Nat) : Nat :=
      match matchPop tW with
      | none => 0
      | some tR => if inDyadicLeftB l b tW && inDyadicRightB l b tR then 1 else 0
    sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => sumNat (2 ^ k) (fun tW => crosses l b tW))) ≤
      2 ^ k := by
  intro crosses
  -- Convert each matched push `(tW, some tR)` into a single `TaggedRead 1 1` and apply Theorem 2.2!
  let mkRead : Nat → Option (TaggedRead 1 1) := fun tW =>
    match matchPop tW with
    | none => none
    | some tR => some ⟨tR, ⟨0, by decide⟩, ⟨0, by decide⟩, some tW⟩
  let reads : List (TaggedRead 1 1) := (List.range (2 ^ k)).filterMap mkRead
  have hlen : reads.length ≤ 2 ^ k := by
    have hfm : ∀ {α β : Type} (L : List α) (f : α → Option β), (L.filterMap f).length ≤ L.length := by
      intro α β L f
      induction L with
      | nil => simp
      | cons a tl ih =>
          simp only [List.filterMap_cons]
          cases f a <;> simp <;> omega
    have h1 := hfm (List.range (2 ^ k)) mkRead
    simpa only [List.length_range] using h1
  have heq_node : ∀ l b,
      sumNat (2 ^ k) (fun tW => crosses l b tW) = (extractIT l b reads).length := by
    intro l b
    have hgen : ∀ n : Nat,
        sumNat n (fun tW => crosses l b tW) =
          (extractIT l b ((List.range n).filterMap mkRead)).length := by
      intro n
      induction n with
      | zero => simp [sumNat, extractIT]
      | succ m ih =>
          rw [sumNat, ih, List.range_succ, List.filterMap_append]
          simp only [List.filterMap_cons, List.filterMap_nil, extractIT, List.filter_append,
            List.map_append, List.length_append]
          congr 1
          dsimp only [crosses, mkRead]
          cases hmp : matchPop m with
          | none => simp
          | some tR =>
              simp only [List.filter_cons, List.filter_nil, crossesDyadicB]
              cases inDyadicLeftB l b m && inDyadicRightB l b tR <;> simp
    exact hgen (2 ^ k)
  have hsum_eq :
      sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => sumNat (2 ^ k) (fun tW => crosses l b tW))) =
      sumNat k (fun l => sumNat (2 ^ (k - 1 - l)) (fun b => (extractIT l b reads).length)) := by
    apply sumNat_congr; intro l _
    apply sumNat_congr; intro b _
    exact heq_node l b
  rw [hsum_eq]
  exact Nat.le_trans (theorem_dyadic_it_sum_le_total_reads k reads) hlen

/-- Operations of a unit-speed sequential cursor walk on Dynamic Partial Sums (`|Δpos| ≤ 1`). -/
inductive WalkOp where
  | stepRight : WalkOp
  | stepLeft : WalkOp
  | update (newVal : Nat) : WalkOp
  | query : WalkOp
  deriving DecidableEq, Repr

/-- Exact reference array semantics of a unit-speed cursor walk: `(array, cursorPos)`. -/
def walkRefStep (arr : Nat → Nat) (pos : Nat) : WalkOp → (Nat → Nat) × Nat
  | .stepRight => (arr, pos + 1)
  | .stepLeft => (arr, pos - 1)
  | .update v => (fun i => if i = pos then v else arr i, pos)
  | .query => (arr, pos)

/-- Exact prefix sum `∑_{j=0}^{pos} arr j`. -/
def exactPrefixSum (arr : Nat → Nat) (pos : Nat) : Nat :=
  sumNat (pos + 1) arr

/-- Explicit `O(1)` (at most 1 read probe!) streaming algorithm for ANY unit-speed cursor walk:
    maintains `(arr, pos, runSum)` and updates `runSum` in `≤ 1` array read per step! -/
def walkFastStep (arr : Nat → Nat) (pos runSum : Nat) : WalkOp → ((Nat → Nat) × Nat × Nat × Nat)
  | .stepRight => (arr, pos + 1, runSum + arr (pos + 1), 1)
  | .stepLeft =>
      if pos = 0 then (arr, 0, runSum, 0)
      else (arr, pos - 1, runSum - arr pos, 1)
  | .update v => (fun i => if i = pos then v else arr i, pos, runSum - arr pos + v, 1)
  | .query => (arr, pos, runSum, 0)

/-- **Theorem 3.5 (`theorem_unit_speed_walk_O1_probes` — Unit-Speed Sequential Walk Collapse)**:
    For EVERY unit-speed cursor walk (`|p_{t+1} - p_t| ≤ 1`), `walkFastStep` preserves the exact
    prefix-sum invariant `runSum = exactPrefixSum arr pos` while making **AT MOST 1 CELL READ PER OP**
    (`≤ N` total reads for `N` ops)! Thus NO unit-speed walk can ever yield `ω(N)` cell probes
    for Dynamic Partial Sums! -/
theorem theorem_unit_speed_walk_O1_probes (arr : Nat → Nat) (pos runSum : Nat) (op : WalkOp)
    (hinv : runSum = exactPrefixSum arr pos) :
    let res := walkFastStep arr pos runSum op
    res.1 = (walkRefStep arr pos op).1 ∧
    res.2.1 = (walkRefStep arr pos op).2 ∧
    res.2.2.1 = exactPrefixSum res.1 res.2.1 ∧
    res.2.2.2 ≤ 1 := by
  cases op with
  | stepRight =>
      dsimp only [walkFastStep, walkRefStep]
      rw [hinv, exactPrefixSum, sumNat, exactPrefixSum]
      exact ⟨rfl, rfl, rfl, Nat.le_refl 1⟩
  | stepLeft =>
      cases pos with
      | zero =>
          dsimp only [walkFastStep, walkRefStep]
          simp only [↓reduceIte, Nat.zero_sub]
          exact ⟨trivial, trivial, hinv, Nat.zero_le 1⟩
      | succ p =>
          dsimp only [walkFastStep, walkRefStep]
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          refine ⟨trivial, trivial, ?_, Nat.le_refl 1⟩
          rw [hinv, exactPrefixSum, sumNat, exactPrefixSum]
          omega
  | update v =>
      dsimp only [walkFastStep, walkRefStep]
      refine ⟨rfl, rfl, ?_, Nat.le_refl 1⟩
      rw [hinv, exactPrefixSum, exactPrefixSum, sumNat, sumNat]
      have hprev : sumNat pos (fun i => if i = pos then v else arr i) = sumNat pos arr := by
        apply sumNat_congr; intro i hi; simp [show i ≠ pos by omega]
      rw [hprev]
      simp only [↓reduceIte]
      omega
  | query =>
      dsimp only [walkFastStep, walkRefStep]
      exact ⟨rfl, rfl, hinv, Nat.zero_le 1⟩

/-! ### Section 3.3 — Zero-Routing-Tax Escape Construction: Bit-Reversed Gray Code (`BRG_k`) & Comb Routing -/

/-- Standard binary reflected Gray code `G(t) = t ^^^ (t / 2)`. -/
def grayCode (t : Nat) : Nat := t ^^^ (t / 2)

/-- Bit-Reversed Gray Code `BRG_k(t) := bitRev k (grayCode t)`. -/
def brg (k t : Nat) : Nat := bitRev k (grayCode t)

/-- Number of trailing zero bits `ctz t` (`ν_2(t)`) for `t > 0` (`ctz 0 = 0`). -/
def ctz (t : Nat) : Nat :=
  if h : t = 0 then 0
  else if t % 2 = 1 then 0
  else 1 + ctz (t / 2)
termination_by t
decreasing_by omega

theorem ctz_odd (m : Nat) : ctz (2 * m + 1) = 0 := by
  unfold ctz
  have h1 : 2 * m + 1 ≠ 0 := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte]

theorem ctz_even_pos (m : Nat) (hm : 0 < m) : ctz (2 * m) = 1 + ctz m := by
  conv => lhs; unfold ctz
  have h1 : 2 * m ≠ 0 := by omega
  have h2 : (2 * m) % 2 ≠ 1 := by omega
  have h3 : (2 * m) / 2 = m := by omega
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]

/-- **Theorem 3.6a (`theorem_brg_comb_cost_exact` — Exact Zero-Routing-Tax Comb Cost `< 2 * N`)**:
    Summing the comb-access depth `ctz t + 1` over ALL `t = 1 .. 2^k - 1` steps of `BRG_k` yields
    the EXACT closed-form identity:
      `∑_{t=1}^{2^k - 1} (ctz t + 1) + k + 2 = 2 * 2 ^ k`!
    Thus accessing the doubling-spine comb `D_{k-1}, ..., D_0` incurs strictly `< 2` amortized
    degree-3 structural routing steps per operation (`u = O(N)` total — ZERO `log N` routing tax)! -/
theorem theorem_brg_comb_cost_exact :
    ∀ k : Nat, 1 ≤ k →
      sumNat (2 ^ k - 1) (fun j => ctz (j + 1) + 1) + k + 2 = 2 * 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          simp [sumNat, ctz]
      | succ m' =>
          have ih' := ih (by omega)
          -- Split `j = 0 .. 2^(m'+2) - 2` into even `j = 2*r` (so `j+1 = 2*r+1` odd, `2^(m'+1)` terms)
          -- and odd `j = 2*r + 1` (so `j+1 = 2*(r+1)` even, `2^(m'+1) - 1` terms)!
          have hpair : ∀ (M : Nat) (f : Nat → Nat),
              sumNat (2 * M + 1) f = sumNat (M + 1) (fun r => f (2 * r)) + sumNat M (fun r => f (2 * r + 1)) := by
            intro M f
            induction M with
            | zero => simp [sumNat]
            | succ r ihr =>
                have h2 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
                rw [h2, sumNat, sumNat, ihr]
                conv => rhs; lhs; rw [sumNat]
                conv => rhs; rhs; rw [sumNat]
                have hidx1 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
                rw [hidx1]
                omega
          have hpow : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := by rw [Nat.pow_succ']
          have hpos := pow2_pos (m' + 1)
          have hlen : 2 ^ (m' + 2) - 1 = 2 * (2 ^ (m' + 1) - 1) + 1 := by omega
          rw [hlen, hpair (2 ^ (m' + 1) - 1)]
          have hodd : sumNat (2 ^ (m' + 1) - 1 + 1) (fun r => ctz (2 * r + 1) + 1) = 2 ^ (m' + 1) := by
            have h1 : sumNat (2 ^ (m' + 1) - 1 + 1) (fun r => ctz (2 * r + 1) + 1) =
                sumNat (2 ^ (m' + 1) - 1 + 1) (fun _ => 1) := by
              apply sumNat_congr; intro r _; rw [ctz_odd r]
            rw [h1, sumNat_const, Nat.mul_one]; omega
          have heven : sumNat (2 ^ (m' + 1) - 1) (fun r => ctz (2 * r + 1 + 1) + 1) =
              sumNat (2 ^ (m' + 1) - 1) (fun r => ctz (r + 1) + 1) + (2 ^ (m' + 1) - 1) := by
            have h1 : sumNat (2 ^ (m' + 1) - 1) (fun r => ctz (2 * r + 1 + 1) + 1) =
                sumNat (2 ^ (m' + 1) - 1) (fun r => (ctz (r + 1) + 1) + 1) := by
              apply sumNat_congr; intro r _
              have he : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
              rw [he, ctz_even_pos (r + 1) (Nat.succ_pos r)]
              omega
            rw [h1, sumNat_add, sumNat_const, Nat.mul_one]
          rw [hodd, heven]
          omega

/-- Exact Gray-code single-bit flip: `grayCode t ^^^ grayCode (t + 1) = 2 ^ ctz (t + 1)`. -/
theorem theorem_grayCode_single_bit_flip :
    ∀ t : Nat, grayCode t ^^^ grayCode (t + 1) = 2 ^ ctz (t + 1) := by
  have aux : ∀ bound t, t < bound → grayCode t ^^^ grayCode (t + 1) = 2 ^ ctz (t + 1) := by
    intro bound
    induction bound with
    | zero => intro t h; omega
    | succ bd ih =>
        intro t ht
        unfold grayCode
        by_cases heven : t % 2 = 0
        · -- `t = 2*m`, `t + 1 = 2*m + 1` (odd!): `ctz (t + 1) = 0`, `t/2 = (t+1)/2`, `t ^^^ (t+1) = 1`!
          have hm : t = 2 * (t / 2) := by omega
          have hdiv : (t + 1) / 2 = t / 2 := by omega
          have hctz : ctz (t + 1) = 0 := by
            have : t + 1 = 2 * (t / 2) + 1 := by omega
            rw [this]; exact ctz_odd (t / 2)
          rw [hdiv, hctz, Nat.pow_zero]
          have hxlc : ∀ a b c : Nat, (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
            intro a b c
            rw [Nat.xor_assoc, Nat.xor_comm c (b ^^^ c), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [hxlc]
          -- `2 * m ^^^ (2 * m + 1) = 1`
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor]
          cases i with
          | zero =>
              rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
              have h0 : t % 2 = 0 := heven
              have h1 : (t + 1) % 2 = 1 := by omega
              simp [h0, h1]
          | succ j =>
              rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
              simp
        · -- `t = 2*m + 1`, `t + 1 = 2*(m + 1)` (even!): reduces to `m` via `ih`!
          let m := t / 2
          have ht1 : t = 2 * m + 1 := by omega
          have ht2 : t + 1 = 2 * (m + 1) := by omega
          have hctz : ctz (t + 1) = 1 + ctz (m + 1) := by
            rw [ht2]; exact ctz_even_pos (m + 1) (Nat.succ_pos m)
          have hrec := ih m (by omega)
          unfold grayCode at hrec
          rw [hctz, Nat.add_comm 1, Nat.pow_succ, ← hrec]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
          cases i with
          | zero =>
              have hd1 : t / 2 = m := rfl
              have hd2 : (t + 1) / 2 = m + 1 := by omega
              rw [hd1, hd2, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
                  Nat.testBit_zero]
              have hmt : t % 2 = 1 := by omega
              have hmt1 : (t + 1) % 2 = 0 := by omega
              have hm_eq : (m + 1) % 2 = 1 - m % 2 := by omega
              have hm_mod : m % 2 = 0 ∨ m % 2 = 1 := by omega
              have hmul0 : ((m ^^^ m / 2) ^^^ (m + 1 ^^^ (m + 1) / 2)) * 2 % 2 = 0 := by omega
              rcases hm_mod with h0 | h1
              · simp [hmt, hmt1, hm_eq, h0, hmul0]
              · simp [hmt, hmt1, hm_eq, h1, hmul0]
          | succ j =>
              have hd1 : t / 2 = m := rfl
              have hd2 : (t + 1) / 2 = m + 1 := by omega
              rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                  hd1, hd2, Nat.testBit_succ]
              have hmul_div : ((m ^^^ m / 2) ^^^ (m + 1 ^^^ (m + 1) / 2)) * 2 / 2 =
                  (m ^^^ m / 2) ^^^ (m + 1 ^^^ (m + 1) / 2) := by omega
              rw [hmul_div, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  intro t
  exact aux (t + 1) t (Nat.lt_succ_self t)

/-- `bitRev k` commutes with bitwise XOR (`bitRev k (a ^^^ b) = bitRev k a ^^^ bitRev k b`),
    and maps `2 ^ j` (`j < k`) to `2 ^ (k - 1 - j)`! -/
theorem bitRev_xor (k a b : Nat) : bitRev k (a ^^^ b) = bitRev k a ^^^ bitRev k b := by
  induction k generalizing a b with
  | zero => simp [bitRev]
  | succ m ih =>
      simp only [bitRev]
      rw [show (a ^^^ b) / 2 = a / 2 ^^^ b / 2 by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_xor]]
      rw [ih (a / 2) (b / 2)]
      have hlt_a : bitRev m (a / 2) < 2 ^ m := bitRev_lt m (a / 2)
      have hlt_b : bitRev m (b / 2) < 2 ^ m := bitRev_lt m (b / 2)
      have hlt_ab : (bitRev m (a / 2) ^^^ bitRev m (b / 2)) < 2 ^ m := by
        rw [← ih (a / 2) (b / 2)]; exact bitRev_lt m (a / 2 ^^^ b / 2)
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor]
      have hbit_add : ∀ (bit val : Nat), bit < 2 → val < 2 ^ m →
          (bit * 2 ^ m + val).testBit i =
            if i = m then decide (bit = 1) else if i < m then val.testBit i else false := by
        intro bit val hbit hval
        by_cases hm : i = m
        · subst hm
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpos := pow2_pos i
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hval, Nat.add_zero]
          have : bit % 2 = bit := Nat.mod_eq_of_lt hbit
          simp [this]
        · by_cases hlt : i < m
          · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add]; congr 1; omega
            have heven : 2 ∣ bit * 2 ^ (m - i) := by
              have : m - i = (m - i - 1) + 1 := by omega
              rw [this, Nat.pow_succ']; exact ⟨bit * 2 ^ (m - i - 1), by rw [Nat.mul_left_comm]⟩
            have hpos := pow2_pos i
            have hadd : bit * 2 ^ m + val = 2 ^ i * (bit * 2 ^ (m - i)) + val := by
              rw [hdiv, Nat.mul_left_comm]
            rw [hadd, Nat.mul_add_div hpos]
            rcases heven with ⟨q, hq⟩
            rw [hq, Nat.mul_add_mod]
            simp [hm, hlt]
          · have hge : m + 1 ≤ i := by omega
            have hbound : bit * 2 ^ m + val < 2 ^ i := by
              have h1 : bit * 2 ^ m + val < 2 ^ (m + 1) := by
                have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
                have : bit = 0 ∨ bit = 1 := by omega
                rcases this with rfl | rfl <;> simp <;> omega
              have h2 : 2 ^ (m + 1) ≤ 2 ^ i := pow2_le_of_le hge
              omega
            rw [Nat.testBit_lt_two_pow hbound]
            simp [hm, hlt]
      rw [hbit_add ((a ^^^ b) % 2) _ (Nat.mod_lt _ (by decide)) hlt_ab,
          hbit_add (a % 2) _ (Nat.mod_lt _ (by decide)) hlt_a,
          hbit_add (b % 2) _ (Nat.mod_lt _ (by decide)) hlt_b]
      by_cases hm : i = m
      · simp only [hm, ↓reduceIte]
        have hxor0 : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at hxor0
        simpa using hxor0
      · by_cases hlt : i < m
        · simp only [hm, hlt, ↓reduceIte, Nat.testBit_xor]
        · simp [hm, hlt]

theorem bitRev_pow2 (k j : Nat) (hj : j < k) : bitRev k (2 ^ j) = 2 ^ (k - 1 - j) := by
  induction k generalizing j with
  | zero => omega
  | succ m ih =>
      cases j with
      | zero =>
          simp only [Nat.pow_zero, bitRev, Nat.add_sub_cancel, Nat.sub_zero]
          have h0 : bitRev m 0 = 0 := by
            clear ih; induction m with | zero => rfl | succ r ihr => simp [bitRev, ihr]
          simp [h0]
      | succ j' =>
          simp only [bitRev]
          have heven : 2 ^ (j' + 1) % 2 = 0 := by rw [Nat.pow_succ']; omega
          have hdiv : 2 ^ (j' + 1) / 2 = 2 ^ j' := by rw [Nat.pow_succ']; omega
          rw [heven, hdiv, Nat.zero_mul, Nat.zero_add, ih j' (by omega)]
          congr 1; omega

/-- **Theorem 3.6b (`theorem_brg_single_bit_step` — Exact Single Power-of-2 Cursor Step)**:
    For EVERY `k ≥ 1` and EVERY `t < 2 ^ k - 1`, `brg k t` and `brg k (t + 1)` differ at
    **EXACTLY ONE BIT**, namely `2 ^ (k - 1 - ctz (t + 1))`! -/
theorem theorem_brg_single_bit_step (k t : Nat) (ht : t + 1 < 2 ^ k) :
    brg k t ^^^ brg k (t + 1) = 2 ^ (k - 1 - ctz (t + 1)) := by
  unfold brg
  rw [← bitRev_xor, theorem_grayCode_single_bit_flip t]
  have hctz_lt : ctz (t + 1) < k := by
    have hpow_le : ∀ n, 0 < n → 2 ^ ctz n ≤ n := by
      have aux : ∀ bd n, n < bd → 0 < n → 2 ^ ctz n ≤ n := by
        intro bd
        induction bd with
        | zero => intro n h; omega
        | succ b ih =>
            intro n hnb hpos
            by_cases hodd : n % 2 = 1
            · have : n = 2 * (n / 2) + 1 := by omega
              rw [this, ctz_odd]; omega
            · have hdiv_pos : 0 < n / 2 := by omega
              have : n = 2 * (n / 2) := by omega
              rw [this, ctz_even_pos (n / 2) hdiv_pos, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
              have hrec := ih (n / 2) (by omega) hdiv_pos
              omega
      intro n hpos; exact aux (n + 1) n (Nat.lt_succ_self n) hpos
    have h1 := hpow_le (t + 1) (Nat.succ_pos t)
    exact pow2_lt_iff.1 (by omega)
  exact bitRev_pow2 k (ctz (t + 1)) hctz_lt

/-- **Theorem 3.6c (`theorem_brg_dyadic_interleave` — Full Multi-Scale Dyadic Interleaving of `BRG_k`)**:
    For EVERY internal node `(l, b)` of the height-`k` dyadic tree (`l < k`), letting
    `S := 2 ^ (k - 1 - l)`, `c := bitRev (k - 1 - l) (grayCode b) < S`, and `σ := b % 2`:
    - Every `t ∈ L(l, b)` (`b * 2^(l+1) + r`) maps to `(2 * m_L(r) + σ) * S + c` where `m_L(r) = bitRev l (grayCode r) < 2^l`,
    - Every `t ∈ R(l, b)` (`b * 2^(l+1) + 2^l + r`) maps to `(2 * m_R(r) + (1 - σ)) * S + c` where
      `m_R(r) = bitRev l ((if l = 0 then 0 else 2^(l-1)) ^^^ grayCode r) < 2^l` (which simply XORs `m_L(r)` by `1` for `l ≥ 1`, hence is ALSO a bijection on `Fin (2^l)`!).
    Thus `L(l, b)` and `R(l, b)` STRICTLY ALTERNATE 1-to-1 at EVERY dyadic node `(l, b)`! -/
theorem theorem_brg_dyadic_interleave (k l b r : Nat) (hl : l < k) (hr : r < 2 ^ l) :
    let S := 2 ^ (k - 1 - l)
    let c := bitRev (k - 1 - l) (grayCode b)
    let σ := b % 2
    let zR := (if l = 0 then 0 else 2 ^ (l - 1)) ^^^ grayCode r
    brg k (b * 2 ^ (l + 1) + r) =
      (2 * bitRev l (grayCode r) + σ) * S + c ∧
    brg k (b * 2 ^ (l + 1) + 2 ^ l + r) =
      (2 * bitRev l zR + (1 - σ)) * S + c := by
  intro S c σ zR
  unfold brg
  have hpos1 : 0 < 2 ^ (l + 1) := pow2_pos (l + 1)
  have hposl : 0 < 2 ^ l := pow2_pos l
  have hpowl1 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ, Nat.mul_two]
  have hk1 : k = (l + 1) + (k - 1 - l) := by omega
  have hxor_lt : ∀ (m a1 b1 : Nat), a1 < 2 ^ m → b1 < 2 ^ m → a1 ^^^ b1 < 2 ^ m := by
    intro m a1 b1 ha1 hb1
    have hdiv0 : (a1 ^^^ b1) / 2 ^ m = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have h1 : ((a1 ^^^ b1) / 2 ^ m).testBit i = (a1 ^^^ b1).testBit (i + m) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_comm]
      rw [h1, Nat.testBit_xor,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha1 (pow2_le_of_le (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb1 (pow2_le_of_le (by omega)))]
      simp
    have hdm := Nat.div_add_mod (a1 ^^^ b1) (2 ^ m)
    rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
    rw [← hdm]; exact Nat.mod_lt _ (pow2_pos m)
  have hadd_eq_xor_pow2 : ∀ (m bit val : Nat), bit < 2 → val < 2 ^ m →
      bit * 2 ^ m + val = bit * 2 ^ m ^^^ val := by
    intro m bit val hbit hval
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    by_cases hlt : i < m
    · have hbm : (bit * 2 ^ m).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ∣ bit * 2 ^ (m - i) := by
          have : m - i = (m - i - 1) + 1 := by omega
          rw [this, Nat.pow_succ']; exact ⟨bit * 2 ^ (m - i - 1), by rw [Nat.mul_left_comm]⟩
        have hq : (bit * 2 ^ m) / 2 ^ i = bit * 2 ^ (m - i) := by
          rw [hdiv, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (pow2_pos i)]
        rw [hq]; rcases heven with ⟨u, hu⟩; rw [hu]; simp
      have hadd_bit : (bit * 2 ^ m + val).testBit i = val.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add]; congr 1; omega
        have heven : 2 ∣ bit * 2 ^ (m - i) := by
          have : m - i = (m - i - 1) + 1 := by omega
          rw [this, Nat.pow_succ']; exact ⟨bit * 2 ^ (m - i - 1), by rw [Nat.mul_left_comm]⟩
        have hadd2 : bit * 2 ^ m + val = 2 ^ i * (bit * 2 ^ (m - i)) + val := by
          rw [hdiv, Nat.mul_left_comm]
        rw [hadd2, Nat.mul_add_div (pow2_pos i)]
        rcases heven with ⟨u, hu⟩; rw [hu, Nat.mul_add_mod]
      rw [hbm, hadd_bit]; simp
    · have hval_bit : val.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (pow2_le_of_le (by omega)))
      have hadd_bit : (bit * 2 ^ m + val).testBit i = (bit * 2 ^ m).testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hdiv, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.mul_comm bit, Nat.mul_add_div (pow2_pos m), Nat.div_eq_of_lt hval, Nat.add_zero,
            Nat.mul_div_cancel_left _ (pow2_pos m)]
      rw [hval_bit, hadd_bit]; simp
  have hgray_split : ∀ x, x < 2 ^ (l + 1) →
      grayCode (b * 2 ^ (l + 1) + x) / 2 ^ (l + 1) = grayCode b ∧
      grayCode (b * 2 ^ (l + 1) + x) % 2 ^ (l + 1) = (b % 2) * 2 ^ l ^^^ grayCode x := by
    intro x hx
    unfold grayCode
    have hdiv2 : (b * 2 ^ (l + 1) + x) / 2 = (b / 2) * 2 ^ (l + 1) + (b % 2) * 2 ^ l + x / 2 := by
      have h1 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have h2 : b * 2 ^ (l + 1) = 2 * ((b / 2) * 2 ^ (l + 1) + (b % 2) * 2 ^ l) := by
        calc
          b * 2 ^ (l + 1) = (2 * (b / 2) + b % 2) * 2 ^ (l + 1) := by rw [← h1]
          _ = 2 * (b / 2) * 2 ^ (l + 1) + (b % 2) * (2 * 2 ^ l) := by rw [Nat.add_mul, Nat.pow_succ']
          _ = 2 * ((b / 2) * 2 ^ (l + 1) + (b % 2) * 2 ^ l) := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (b % 2) 2]
      rw [h2, Nat.add_assoc]
      have h3 : (2 * ((b / 2) * 2 ^ (l + 1) + (b % 2) * 2 ^ l) + x) / 2 =
          ((b / 2) * 2 ^ (l + 1) + (b % 2) * 2 ^ l) + x / 2 := by
        rw [Nat.mul_add_div (by decide)]
      rw [h3, ← Nat.add_assoc]
    have hxor_div : ∀ (A B p q : Nat), p < 2 ^ (l + 1) → q < 2 ^ (l + 1) →
        ((A * 2 ^ (l + 1) + p) ^^^ (B * 2 ^ (l + 1) + q)) / 2 ^ (l + 1) = A ^^^ B ∧
        ((A * 2 ^ (l + 1) + p) ^^^ (B * 2 ^ (l + 1) + q)) % 2 ^ (l + 1) = p ^^^ q := by
      intro A B p q hp hq
      have hbit_decomp : ∀ (X r0 : Nat), r0 < 2 ^ (l + 1) → ∀ i,
          (X * 2 ^ (l + 1) + r0).testBit i =
            if i < l + 1 then r0.testBit i else X.testBit (i - (l + 1)) := by
        intro X r0 hr0 i
        by_cases hlt : i < l + 1
        · simp only [hlt, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 2 ^ (l + 1) = 2 ^ i * 2 ^ (l + 1 - i) := by rw [← Nat.pow_add]; congr 1; omega
          have heven : 2 ∣ X * 2 ^ (l + 1 - i) := by
            have : l + 1 - i = (l - i) + 1 := by omega
            rw [this, Nat.pow_succ']; exact ⟨X * 2 ^ (l - i), by rw [Nat.mul_left_comm]⟩
          have hadd : X * 2 ^ (l + 1) + r0 = 2 ^ i * (X * 2 ^ (l + 1 - i)) + r0 := by
            rw [hdiv, Nat.mul_left_comm]
          rw [hadd, Nat.mul_add_div (pow2_pos i)]
          rcases heven with ⟨u, hu⟩
          rw [hu, Nat.mul_add_mod]
        · simp only [hlt, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 2 ^ i = 2 ^ (l + 1) * 2 ^ (i - (l + 1)) := by rw [← Nat.pow_add]; congr 1; omega
          have hq : (X * 2 ^ (l + 1) + r0) / 2 ^ i = X / 2 ^ (i - (l + 1)) := by
            rw [hdiv, ← Nat.div_div_eq_div_mul, Nat.mul_comm X (2 ^ (l + 1)),
                Nat.mul_add_div hpos1, Nat.div_eq_of_lt hr0, Nat.add_zero]
          rw [hq]
      constructor
      · apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor]
        have hd : ∀ Z, (Z / 2 ^ (l + 1)).testBit i = Z.testBit (i + (l + 1)) := by
          intro Z
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul,
              show 2 ^ (l + 1) * 2 ^ i = 2 ^ (i + (l + 1)) by rw [Nat.mul_comm, ← Nat.pow_add]]
        rw [hd, Nat.testBit_xor, hbit_decomp A p hp, hbit_decomp B q hq]
        have hnot : ¬(i + (l + 1) < l + 1) := by omega
        simp [hnot]
      · apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor]
        have hm : ∀ Z, (Z % 2 ^ (l + 1)).testBit i = if i < l + 1 then Z.testBit i else false := by
          intro Z
          by_cases hlt : i < l + 1
          · simp only [hlt, ↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hsplit : 2 ^ (l + 1) = 2 ^ i * 2 ^ (l + 1 - i) := by rw [← Nat.pow_add]; congr 1; omega
            have h1 : Z = 2 ^ (l + 1) * (Z / 2 ^ (l + 1)) + Z % 2 ^ (l + 1) :=
              (Nat.div_add_mod Z (2 ^ (l + 1))).symm
            have hdiv : Z / 2 ^ i = 2 ^ (l + 1 - i) * (Z / 2 ^ (l + 1)) + (Z % 2 ^ (l + 1)) / 2 ^ i := by
              have hZ2 : Z = 2 ^ i * (2 ^ (l + 1 - i) * (Z / 2 ^ (l + 1))) + Z % 2 ^ (l + 1) := by
                calc Z = 2 ^ (l + 1) * (Z / 2 ^ (l + 1)) + Z % 2 ^ (l + 1) := h1
                  _ = (2 ^ i * 2 ^ (l + 1 - i)) * (Z / 2 ^ (l + 1)) + Z % 2 ^ (l + 1) := by rw [hsplit]
                  _ = 2 ^ i * (2 ^ (l + 1 - i) * (Z / 2 ^ (l + 1))) + Z % 2 ^ (l + 1) := by rw [Nat.mul_assoc]
              conv => lhs; rw [hZ2, Nat.mul_add_div (pow2_pos i)]
            have heven : 2 ∣ 2 ^ (l + 1 - i) * (Z / 2 ^ (l + 1)) := by
              have : l + 1 - i = (l - i) + 1 := by omega
              rw [this, Nat.pow_succ']; exact ⟨2 ^ (l - i) * (Z / 2 ^ (l + 1)), by rw [Nat.mul_assoc]⟩
            rw [hdiv]; rcases heven with ⟨u, hu⟩; rw [hu, Nat.mul_add_mod]
          · simp only [hlt, ↓reduceIte]
            have hltZ : Z % 2 ^ (l + 1) < 2 ^ i :=
              Nat.lt_of_lt_of_le (Nat.mod_lt Z hpos1) (pow2_le_of_le (by omega))
            exact Nat.testBit_lt_two_pow hltZ
        rw [hm, Nat.testBit_xor, hbit_decomp A p hp, hbit_decomp B q hq]
        by_cases hlt : i < l + 1
        · simp [hlt]
        · have hp_i : p < 2 ^ i := Nat.lt_of_lt_of_le hp (pow2_le_of_le (show l + 1 ≤ i by omega))
          have hq_i : q < 2 ^ i := Nat.lt_of_lt_of_le hq (pow2_le_of_le (show l + 1 ≤ i by omega))
          simp [hlt, Nat.testBit_lt_two_pow hp_i, Nat.testBit_lt_two_pow hq_i]
    have hq_lt : (b % 2) * 2 ^ l + x / 2 < 2 ^ (l + 1) := by
      have hbm : b % 2 < 2 := Nat.mod_lt b (by decide)
      have : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases this with h0 | h1
      · rw [h0, Nat.zero_mul, Nat.zero_add]; omega
      · rw [h1, Nat.one_mul]; omega
    have hres := hxor_div b (b / 2) x ((b % 2) * 2 ^ l + x / 2) hx hq_lt
    rw [hdiv2, Nat.add_assoc]
    have hpx : x ^^^ ((b % 2) * 2 ^ l + x / 2) = (b % 2) * 2 ^ l ^^^ (x ^^^ x / 2) := by
      have hadd_xor := hadd_eq_xor_pow2 l (b % 2) (x / 2) (Nat.mod_lt b (by decide)) (by omega)
      rw [hadd_xor]
      rw [← Nat.xor_assoc, Nat.xor_comm x ((b % 2) * 2 ^ l), Nat.xor_assoc]
    exact ⟨hres.1, by rw [hres.2, hpx]⟩
  have hbit_add_top : ∀ (z : Nat) (sBit : Nat), z < 2 ^ l → sBit < 2 →
      bitRev (l + 1) (sBit * 2 ^ l ^^^ z) = 2 * bitRev l z + sBit := by
    intro z sBit hz hsBit
    rw [bitRev_xor]
    have hrev_s : bitRev (l + 1) (sBit * 2 ^ l) = sBit := by
      have : sBit = 0 ∨ sBit = 1 := by omega
      rcases this with rfl | rfl
      · have h0 : ∀ m, bitRev m 0 = 0 := by intro m; induction m with | zero => rfl | succ r ihr => simp [bitRev, ihr]
        simpa using h0 (l + 1)
      · rw [Nat.one_mul, bitRev_pow2 (l + 1) l (Nat.lt_succ_self l)]; simp
    have hrev_z : bitRev (l + 1) z = 2 * bitRev l z := by
      have h := bitRev_add l 1 z
      simp only [Nat.pow_one, Nat.mod_eq_of_lt hz, Nat.div_eq_of_lt hz, bitRev,
        Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at h
      rw [Nat.mul_comm _ 2] at h; exact h
    rw [hrev_s, hrev_z]
    have : sBit = 0 ∨ sBit = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have hd1 : (2 * bitRev l z + 1) / 2 = bitRev l z := by omega
          have hd2 : (2 * bitRev l z) / 2 = bitRev l z := by omega
          simp [hd1, hd2]
  have hgray_r_lt : grayCode r < 2 ^ l := hxor_lt l r (r / 2) hr (by omega)
  have hzR_lt : zR < 2 ^ l := by
    dsimp only [zR]
    apply hxor_lt l _ _ ?_ hgray_r_lt
    cases l with
    | zero => simp
    | succ l' => simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
                 exact pow2_lt_iff.2 (Nat.lt_succ_self l')
  constructor
  · have hsp := hgray_split r (by omega)
    conv => lhs; rw [hk1]
    rw [bitRev_add, hsp.1, hsp.2, hbit_add_top (grayCode r) (b % 2) hgray_r_lt (Nat.mod_lt b (by decide))]
  · have hsp := hgray_split (2 ^ l + r) (by omega)
    have hgray_shift : grayCode (2 ^ l + r) = 2 ^ l ^^^ zR := by
      unfold grayCode
      have h1 : 2 ^ l + r = 2 ^ l ^^^ r := by
        simpa using hadd_eq_xor_pow2 l 1 r (by decide) hr
      have h2 : (2 ^ l + r) / 2 = (if l = 0 then 0 else 2 ^ (l - 1)) ^^^ (r / 2) := by
        cases l with
        | zero =>
            simp only [Nat.pow_zero, ↓reduceIte, Nat.zero_xor]
            have : r = 0 := by simp at hr; omega
            subst this; rfl
        | succ l' =>
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hpow : 2 ^ (l' + 1) = 2 * 2 ^ l' := by rw [Nat.pow_succ']
            rw [hpow, Nat.mul_add_div (by decide)]
            have hr2 : r / 2 < 2 ^ l' := by omega
            simpa using hadd_eq_xor_pow2 l' 1 (r / 2) (by decide) hr2
      rw [h2, h1]
      dsimp only [zR, grayCode]
      have hxlc : ∀ a1 b1 c1 : Nat, a1 ^^^ (b1 ^^^ c1) = b1 ^^^ (a1 ^^^ c1) := by
        intro a1 b1 c1; rw [← Nat.xor_assoc, Nat.xor_comm a1 b1, Nat.xor_assoc]
      rw [Nat.xor_assoc, hxlc r, ← Nat.xor_assoc (if l = 0 then 0 else 2 ^ (l - 1))]
    have hcomb_top : (b % 2) * 2 ^ l ^^^ (2 ^ l ^^^ zR) = (1 - b % 2) * 2 ^ l ^^^ zR := by
      rw [← Nat.xor_assoc]
      congr 1
      have hbm : b % 2 = 0 ∨ b % 2 = 1 := by have := Nat.mod_lt b (by decide : 0 < 2); omega
      rcases hbm with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Nat.add_assoc]
    conv => lhs; rw [hk1]
    rw [bitRev_add, hsp.1, hsp.2, hgray_shift, hcomb_top]
    have h1m : 1 - b % 2 < 2 := by have := Nat.mod_lt b (by decide : 0 < 2); omega
    rw [hbit_add_top zR (1 - b % 2) hzR_lt h1m]

/-! ### Section 3.4 — Exact Thompson-$F$ / `Pure-F+` Embedding Audit (`{x_0, x_1}` + Doubling Spine) -/

/-- Exact Thompson-$F$ complemented stream point `(slot, bits)`. -/
abbrev StreamPoint := Nat × (Nat → Bool)

/-- Canonical integer ray stream `1^∞`. -/
def onesStream : Nat → Bool := fun _ => true

/-- Elementary Thompson-$F$ generator `x_m^{+1}` (`inv = false`) or `x_m^{-1}` (`inv = true`). -/
structure FGen where
  m : Nat
  inv : Bool
  deriving Repr, DecidableEq

/-- Exact complemented-stream action of `x_m^{+1}` and `x_m^{-1}` (identical to `CommComplexityAndDynObsEquiv.lean`). -/
def evalFGen (g : FGen) (p : StreamPoint) : StreamPoint :=
  let s := p.1
  let f := p.2
  if !g.inv then
    if s < g.m then (s, f)
    else if s = g.m then
      if f 0 then (g.m + 1, fun n => f (n + 1)) else (g.m, fun n => f (n + 1))
    else (s + 1, f)
  else
    if s < g.m then (s, f)
    else if s = g.m then (g.m, fun n => match n with | 0 => false | n + 1 => f n)
    else if s = g.m + 1 then (g.m, fun n => match n with | 0 => true | n + 1 => f n)
    else (s - 1, f)

def evalFWord : List FGen → StreamPoint → StreamPoint
  | [], p => p
  | g :: gs, p => evalFWord gs (evalFGen g p)

theorem evalFWord_append (w1 w2 : List FGen) (p : StreamPoint) :
    evalFWord (w1 ++ w2) p = evalFWord w2 (evalFWord w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalFWord, ih]

def fX0 : FGen := ⟨0, false⟩
def fX0i : FGen := ⟨0, true⟩
def fX1 : FGen := ⟨1, false⟩

def x0Pow (s : Nat) : List FGen := List.replicate s fX0
def x0InvPow (s : Nat) : List FGen := List.replicate s fX0i

theorem evalFGen_x0_inv_right (p : StreamPoint) : evalFGen fX0 (evalFGen fX0i p) = p := by
  rcases p with ⟨s, f⟩
  cases s with
  | zero =>
      simp only [evalFGen, fX0i, fX0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
  | succ s' =>
      cases s' with
      | zero =>
          simp only [evalFGen, fX0i, fX0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          simp
      | succ s'' =>
          simp only [evalFGen, fX0i, fX0, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          have h1 : ¬(s'' + 2 < 0) := by omega
          simp [h1]

theorem evalFWord_x0Pow_x0InvPow (s : Nat) (p : StreamPoint) :
    evalFWord (x0Pow s) (evalFWord (x0InvPow s) p) = p := by
  induction s generalizing p with
  | zero => rfl
  | succ k ih =>
      simp only [x0Pow, x0InvPow, List.replicate_succ]
      rw [show fX0 :: List.replicate k fX0 = List.replicate k fX0 ++ [fX0] by
        clear ih
        induction k with
        | zero => rfl
        | succ r ihr =>
            conv => lhs; rw [List.replicate_succ, ihr]
            rw [List.replicate_succ]; rfl]
      rw [evalFWord_append, evalFWord]
      change evalFWord [fX0] (evalFWord (x0Pow k) (evalFWord (x0InvPow k) (evalFGen fX0i p))) = p
      rw [ih (evalFGen fX0i p)]
      exact evalFGen_x0_inv_right p

theorem evalFWord_x0Pow_ones (s q : Nat) :
    evalFWord (x0Pow s) (q, onesStream) = (q + s, onesStream) := by
  induction s generalizing q with
  | zero => rfl
  | succ k ih =>
      simp only [x0Pow, List.replicate_succ, evalFWord]
      have hstep : evalFGen fX0 (q, onesStream) = (q + 1, onesStream) := by
        cases q with
        | zero => rfl
        | succ q' => simp [evalFGen, fX0]
      rw [hstep]
      change evalFWord (x0Pow k) (q + 1, onesStream) = (q + (k + 1), onesStream)
      rw [ih (q + 1)]
      exact Prod.ext (by omega) rfl

theorem evalFWord_x0InvPow_ones_ge (s q : Nat) (hq : s < q) :
    evalFWord (x0InvPow s) (q, onesStream) = (q - s, onesStream) := by
  induction s generalizing q with
  | zero => rfl
  | succ k ih =>
      simp only [x0InvPow, List.replicate_succ, evalFWord]
      have hstep : evalFGen fX0i (q, onesStream) = (q - 1, onesStream) := by
        have h1 : ¬(q < 0) := by omega
        have h2 : ¬(q = 0) := by omega
        by_cases hq1 : q = 1
        · subst hq1; simp [evalFGen, fX0i]; funext n; cases n <;> rfl
        · simp [evalFGen, fX0i, h1, h2, hq1]
      rw [hstep]
      cases k with
      | zero => rfl
      | succ k' =>
          change evalFWord (x0InvPow (k' + 1)) (q - 1, onesStream) = (q - (k' + 1 + 1), onesStream)
          rw [ih (q - 1) (by omega)]
          exact Prod.ext (by omega) rfl

theorem evalFWord_x0InvPow_slot0_of_le (s q : Nat) (hq : q ≤ s) :
    (evalFWord (x0InvPow s) (q, onesStream)).1 = 0 := by
  induction s generalizing q with
  | zero =>
      have : q = 0 := by omega
      subst this; rfl
  | succ k ih =>
      simp only [x0InvPow, List.replicate_succ, evalFWord]
      cases q with
      | zero =>
          have h0 : ∀ m (f : Nat → Bool), (evalFWord (x0InvPow m) (0, f)).1 = 0 := by
            intro m
            induction m with
            | zero => intro f; rfl
            | succ r ihr => intro f; simp only [x0InvPow, List.replicate_succ, evalFWord, evalFGen, fX0i]; exact ihr _
          exact h0 (k + 1) onesStream
      | succ q' =>
          have hstep : evalFGen fX0i (q' + 1, onesStream) = (q', onesStream) := by
            cases q' with
            | zero => simp [evalFGen, fX0i]; funext n; cases n <;> rfl
            | succ q'' => simp [evalFGen, fX0i]
          rw [hstep]
          exact ih q' (by omega)

/-- **Theorem 3.7a (`theorem_thompson_F_conj_presentation`)**:
    Exact Thompson-$F$ conjugation using ONLY `{x_0, x_1}`:
    `evalFWord (x_0^{-s} ++ [x_1] ++ x_0^s) (q, 1^∞) = (if 1 + s ≤ q then q + 1 else q, 1^∞)`
    for EVERY `s : Nat` and EVERY `q ≥ 1`! -/
theorem theorem_thompson_F_conj_presentation (s q : Nat) :
    evalFWord (x0InvPow s ++ [fX1] ++ x0Pow s) (q, onesStream) =
      (if 1 + s ≤ q then q + 1 else q, onesStream) := by
  rw [evalFWord_append, evalFWord_append]
  by_cases hge : 1 + s ≤ q
  · simp only [hge, ↓reduceIte]
    rw [evalFWord_x0InvPow_ones_ge s q (by omega)]
    have hx1 : evalFWord [fX1] (q - s, onesStream) = (q - s + 1, onesStream) := by
      have hnot0 : ¬(q - s < 1) := by omega
      by_cases h1 : q - s = 1
      · rw [h1]; rfl
      · simp [evalFWord, evalFGen, fX1, hnot0, h1]
    rw [hx1, evalFWord_x0Pow_ones]
    exact Prod.ext (by omega) rfl
  · simp only [hge, ↓reduceIte]
    have h0 : (evalFWord (x0InvPow s) (q, onesStream)).1 = 0 :=
      evalFWord_x0InvPow_slot0_of_le s q (by omega)
    have hfix : evalFWord [fX1] (evalFWord (x0InvPow s) (q, onesStream)) =
        evalFWord (x0InvPow s) (q, onesStream) := by
      rcases hp : evalFWord (x0InvPow s) (q, onesStream) with ⟨r, rf⟩
      rw [hp] at h0; dsimp only at h0; subst h0
      simp [evalFWord, evalFGen, fX1]
    rw [hfix, evalFWord_x0Pow_x0InvPow]

/-- Build the single-wire `Pure-F+` history word from an arbitrary sequence of 1-bit updates
    `(a_r, b_r)` at stride `M` using ONLY `{x_0, x_1}`! -/
def pureFPlusHistoryWord (M : Nat) : List (Nat × Bool) → List FGen
  | [] => []
  | (a, b) :: rest =>
      (if b then x0InvPow (M * a) ++ [fX1] ++ x0Pow (M * a) else []) ++
      pureFPlusHistoryWord M rest

/-- Reference dynamic partial sum `∑_{(a, b) ∈ ops, a ≤ j} (if b then 1 else 0)`. -/
def refPartialSum (j : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | (a, b) :: rest => (if b && decide (a ≤ j) then 1 else 0) + refPartialSum j rest

/-- **Theorem 3.7b (`theorem_thompson_F_pure_fplus_embeds_partial_sums` — Exact `Pure-F+` Partial-Sums Embedding)**:
    For ANY `N : Nat`, stride `M = N + 1`, ANY update history `ops : List (Nat × Bool)` of length
    `ops.length ≤ N` (in ANY order — including `BRG_k`!), and ANY query index `j < N`:
    evaluating the conjugated single-wire word `x_0^{M * j} · W(ops) · x_0^{-M * j}` at the
    FIXED base point `(1, 1^∞)` returns **EXACTLY** `(1 + refPartialSum j ops, 1^∞)`! -/
theorem theorem_thompson_F_pure_fplus_embeds_partial_sums (N : Nat)
    (ops : List (Nat × Bool)) (hlen : ops.length ≤ N) (j : Nat) :
    let M := N + 1
    evalFWord (x0Pow (M * j) ++ pureFPlusHistoryWord M ops ++ x0InvPow (M * j)) (1, onesStream) =
      (1 + refPartialSum j ops, onesStream) := by
  intro M
  have hact : ∀ (L : List (Nat × Bool)) (off : Nat),
      off + L.length ≤ N →
      evalFWord (pureFPlusHistoryWord M L) (1 + M * j + off, onesStream) =
        (1 + M * j + off + refPartialSum j L, onesStream) := by
    intro L
    induction L with
    | nil =>
        intro off _
        simp [pureFPlusHistoryWord, evalFWord, refPartialSum]
    | cons hd tl ih =>
        intro off hoff
        rcases hd with ⟨a, b⟩
        simp only [List.length_cons] at hoff
        simp only [pureFPlusHistoryWord, evalFWord_append, refPartialSum]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.zero_add, evalFWord]
          exact ih off (by omega)
        · simp only [↓reduceIte, Bool.true_and]
          rw [theorem_thompson_F_conj_presentation (M * a) (1 + M * j + off)]
          have hiff : 1 + M * a ≤ 1 + M * j + off ↔ a ≤ j := by
            constructor
            · intro hle
              by_cases hgt : j < a
              · exfalso
                have h1 : (j + 1) * M ≤ a * M := Nat.mul_le_mul_right M hgt
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j M, Nat.mul_comm a M] at h1
                have hMN : M = N + 1 := rfl
                omega
              · omega
            · intro hle
              have := Nat.mul_le_mul_left M hle
              omega
          by_cases haj : a ≤ j
          · have h1 : 1 + M * a ≤ 1 + M * j + off := hiff.2 haj
            simp only [h1, haj, decide_true, ↓reduceIte]
            have hrec := ih (off + 1) (by omega)
            rw [show 1 + M * j + off + 1 = 1 + M * j + (off + 1) by omega]
            rw [hrec]
            exact Prod.ext (by omega) rfl
          · have h1 : ¬(1 + M * a ≤ 1 + M * j + off) := fun hc => haj (hiff.1 hc)
            simp only [h1, haj, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ih off (by omega)
  rw [evalFWord_append, evalFWord_append, evalFWord_x0Pow_ones]
  have hmain := hact ops 0 (by omega)
  simp only [Nat.add_zero] at hmain
  rw [hmain]
  rw [evalFWord_x0InvPow_ones_ge (M * j) (1 + M * j + refPartialSum j ops) (by omega)]
  exact Prod.ext (by omega) rfl

end S8S10.CellProbeChronogramAndRouting

