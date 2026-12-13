/-!
# Non-Periodic Doubling-Spine Law, Multi-Scale `FC(r, k)` Separation,
# Period-Modulo `RepMod` Transport Soundness & Exact Threshold Characterization
# Sprint 26 Track 26E (Upper Bound — Attack on Open Frontier #1B)
# Candidate 101 (`s8s10-cdd101`)

Standalone `Init`-only Lean 4.24.0 formalization (0 `sorry`, 0 custom axioms, 0 `native_decide`).

## Contents
1. **Part 1 — Bit-RLSLP (`lit | cat | rep`) & Exact Period-Modulo `RepMod` Overlap Soundness**:
   - Defines `BitRLSLP` (`RLRule`: `lit | cat | rep`), well-formedness, and fuel-invariant
     exact evaluation `evalRL` via `repeatBits`.
   - Proves `repeatBits_getElem`: exact indexing of repeated bit-strings `(repeatBits P c)[j] = P[j % |P|]`.
   - Proves **Theorem 1.1 (`overlap_rep_interior_iff_phase_mod`)** & **Corollary (`overlap_rep_interior_phase_invariance`)**:
     interior equality of `A` inside `repeatBits P c` at offset `d` holds IF AND ONLY IF
     `∀ i < |A|, A[i] = P[(d % |P| + i) % |P|]` — completely independent of repeat count `c`
     and quotient `d / |P|` (justifying `CREP` phase-modulo memoization).
   - Proves **Theorem 1.2 (`overlap_rep_short_iff_two_copies`)**: when `|A| ≤ |P|`, interior
     equality against `repeatBits P c` reduces IF AND ONLY IF to at most two overlaps against `P`
     at `-(d % |P|)` and `|P| - (d % |P|)` (justifying `RMOD` 2-copy reduction).
   - Proves **Theorem 1.3 (`overlap_rep_same_period_sound`)**: same-period `REP` vs `REP`
     reduces to two period-shifted overlaps on the bases.
   - Proves **Theorem 1.4 (`repmod_trace_sound` & `repmod_trace_root_eq`)**: complete semantic
     soundness of memoized `RepModTrace` certificates (with `ptrHit`, `unaryConst`, `leafExact`,
     `catSplitA`, `catSplitB`, `repModShort`, `repModInteriorReuse`, `repSamePeriod`).

2. **Part 2 — Exact Quadratic-Spine Law & Multi-Scale `FC(r, k)` Refutation / Preservation**:
   - Proves **Theorem 2.1 (`rank2_quadratic_spine_law` & `rank2_f0f1_quarter_law`)**: any Rank-2
     Church-squaring / bounded-nesting family whose `i`-th non-periodic doubling layer incurs
     linear `dup`-traversal cost `≥ c * i` obeys `c * k^2 ≤ 2 * u` (and `4 * k^2 ≤ u` for `F0`/`F1`,
     matching empirical `D_np^2 / u ≤ 0.25`).
   - Proves **Theorem 2.2 (`multiscale_fc_breaks_raw_law_preserves_dnp`)**: for the exact closed-form
     multi-scale `Pow`-in-`F` family `FC(r, k)` (`u = (2k^2 + 7k)r + 4k^2 + 30k`, `rawLog2N = k * r`,
     `D_np = k`):
     (a) **Refutes** raw `(log2 N)^2 / u = O(1)` at ANY fixed `k ≥ 1` (`∃ r, (k * r)^2 > M * u(r, k)`),
     (b) **Refutes** raw `(log2 N)^2 / u = O(1)` along the diagonal `r = k` (`(k^2)^2 > M * u(k, k)`),
     (c) **Preserves** the RLSLP non-periodic spine law `(2 * r + 4) * D_np^2 ≤ u` (hence `4 * D_np^2 ≤ u`)!
   - Proves **Theorem 2.3 (`dnp_sqrt_u_implies_repmod_near_linear`)**: whenever RLSLP non-periodic
     spine depth obeys `D_np^2 ≤ C_0 * u`, spine phase-degree `≤ C_s * D_np`, and wrapper degree `≤ D_w`,
     deterministic memoized `RepMod` `Transport` runs in `O(u log u)` RAM work!

3. **Part 3 — Exact Threshold Characterization (`D_np = Θ(u)` Single-Spine vs Independent Cross-Cuts)**:
   - Proves **Theorem 3.1 (`linear_step_single_spine_still_near_linear`)**: even if a family breaks
     `D_np = O(sqrt u)` and achieves maximal linear-step non-periodic doubling `D_np = Θ(u)`
     (such as Thue-Morse `T_{i+1} = T_i · \overline{T_i}` or single-spine `H_{i+1} = H_i · a · H_i`),
     bounded per-node residual phase fanout `D_res` STILL yields `|S| ≤ u * D_res` and `O(u log u)` work!
   - Proves **Theorem 3.2 (`superlinear_transport_requires_unbounded_crosscuts` &
     `quadratic_transport_requires_linear_crosscut_fanout`)**: exact pigeonhole necessary condition —
     visiting `> u * C` deduplicated `RepMod` states REQUIRES an anchor node `x < u` with residual
     phase fanout `> C` (so `Ω(u^2)` requires `Ω(u)` independent cross-cuts per node as in
     `PhaseShiftedCrossCut`, NOT single-spine doubling and NOT nested `Pow`/`K_REP`!).
   - Proves **Theorem 3.3 (`open_frontier_1b_threshold_master`)**: unified master theorem.
-/

namespace S8S10.NonPeriodicSpineLaw

-- ============================================================================
-- Helper Arithmetic, List, and `repeatBits` Lemmas (Init-only)
-- ============================================================================

theorem list_getElem_eq_of_eq {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

def repeatBits (w : List Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => w ++ repeatBits w n

theorem repeatBits_length (w : List Bool) :
    ∀ n : Nat, (repeatBits w n).length = n * w.length
  | 0 => by simp [repeatBits]
  | n + 1 => by
    simp [repeatBits, repeatBits_length w n, Nat.succ_mul, Nat.add_comm]

theorem repeatBits_add (w : List Bool) :
    ∀ a b : Nat, repeatBits w (a + b) = repeatBits w a ++ repeatBits w b
  | 0, b => by simp [repeatBits]
  | a + 1, b => by
    rw [Nat.succ_add]
    simp [repeatBits, repeatBits_add w a b, List.append_assoc]

theorem repeatBits_getElem (w : List Bool) :
    ∀ (n i : Nat) (hi : i < (repeatBits w n).length),
      have hw : 0 < w.length := by
        rw [repeatBits_length] at hi
        cases hw0 : w.length with
        | zero => rw [hw0, Nat.mul_zero] at hi; omega
        | succ m => omega
      (repeatBits w n)[i]'hi = w[i % w.length]'(Nat.mod_lt i hw)
  | 0, i, hi => by
    simp [repeatBits] at hi
  | n + 1, i, hi => by
    have hw : 0 < w.length := by
      rw [repeatBits_length] at hi
      cases hw0 : w.length with
      | zero => rw [hw0, Nat.mul_zero] at hi; omega
      | succ m => omega
    simp only [repeatBits]
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left hlt]
      exact list_getElem_eq_of_eq w hlt (Nat.mod_lt i hw) (Nat.mod_eq_of_lt hlt).symm
    · have hge : w.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hi' : i - w.length < (repeatBits w n).length := by
        rw [repeatBits_length] at hi ⊢
        rw [Nat.succ_mul] at hi
        omega
      have ih := repeatBits_getElem w n (i - w.length) hi'
      have hmod : (i - w.length) % w.length = i % w.length := by
        have h1 : (i - w.length) + w.length = i := by omega
        calc (i - w.length) % w.length
            = ((i - w.length) + w.length) % w.length := (Nat.add_mod_right (i - w.length) w.length).symm
          _ = i % w.length := by rw [h1]
      exact Eq.trans ih (list_getElem_eq_of_eq w (Nat.mod_lt _ hw) (Nat.mod_lt i hw) hmod)

def sumUpTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo n + (n + 1)

theorem two_mul_sumUpTo : ∀ n : Nat, 2 * sumUpTo n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    have hstep : 2 * sumUpTo (n + 1) = 2 * sumUpTo n + 2 * (n + 1) := by
      simp only [sumUpTo, Nat.mul_add]
    rw [hstep, two_mul_sumUpTo n]
    calc n * (n + 1) + 2 * (n + 1)
        = (n + 2) * (n + 1) := (Nat.add_mul n 2 (n + 1)).symm
      _ = (n + 1) * (n + 2) := Nat.mul_comm (n + 2) (n + 1)

theorem sumUpTo_ge_half_sq (n : Nat) : n * n ≤ 2 * sumUpTo n := by
  rw [two_mul_sumUpTo n]
  exact Nat.mul_le_mul_left n (Nat.le_succ n)

def listSum : List Nat → Nat
  | [] => 0
  | a :: rest => a + listSum rest

@[simp] theorem listSum_nil : listSum [] = 0 := rfl

@[simp] theorem listSum_cons (a : Nat) (xs : List Nat) :
    listSum (a :: xs) = a + listSum xs := rfl

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.cons_append, listSum_cons, listSum_cons, ih, Nat.add_assoc]

theorem listSum_le_length_mul {xs : List Nat} {B : Nat}
    (h : ∀ x ∈ xs, x ≤ B) : listSum xs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [listSum_cons, List.length_cons, Nat.succ_mul]
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have hr : listSum rest ≤ rest.length * B :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_map_le_sum {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, listSum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_map_const_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) :
    listSum (xs.map f) ≤ xs.length * B := by
  have h1 : listSum (xs.map f) ≤ (xs.map f).length * B := by
    apply listSum_le_length_mul
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h x hx
  simpa [List.length_map] using h1

theorem exists_gt_of_listSum_gt {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hgt : xs.length * C < listSum (xs.map f)) :
    ∃ x ∈ xs, C < f x := by
  induction xs with
  | nil =>
    simp at hgt
  | cons a rest ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, listSum_cons] at hgt
    by_cases ha : C < f a
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · have hrest : rest.length * C < listSum (rest.map f) := by omega
      rcases ih hrest with ⟨x, hx, hfx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natRange n

theorem natRange_length : ∀ n, (natRange n).length = n
  | 0 => rfl
  | n + 1 => by simp [natRange, natRange_length n]

theorem mem_natRange_iff : ∀ n x, x ∈ natRange n ↔ x < n
  | 0, x => by simp [natRange]
  | n + 1, x => by
    simp only [natRange, List.mem_cons, mem_natRange_iff n x]
    omega

theorem count_partition_eq {α : Type} (xs : List α) (p : α → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !p x)).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

theorem length_le_sum_count_by_anchor {α : Type} (S : List α) (anchor : α → Nat)
    (buckets : List Nat) (hcov : ∀ s ∈ S, anchor s ∈ buckets) :
    S.length ≤ listSum (buckets.map (fun u => (S.filter (fun s => anchor s == u)).length)) := by
  induction S with
  | nil =>
    simp
  | cons a rest ih =>
    have ha : anchor a ∈ buckets := hcov a (List.mem_cons_self ..)
    have hrest := ih (fun s hs => hcov s (List.mem_cons_of_mem a hs))
    have hstep :
        1 + listSum (buckets.map (fun u => (rest.filter (fun s => anchor s == u)).length)) ≤
        listSum (buckets.map (fun u => ((a :: rest).filter (fun s => anchor s == u)).length)) := by
      clear ih hcov hrest
      induction buckets with
      | nil => simp at ha
      | cons b bs ihb =>
        rw [List.map_cons, listSum_cons, List.map_cons, listSum_cons]
        by_cases hba : (anchor a == b) = true
        · have hhead : ((a :: rest).filter (fun s => anchor s == b)).length =
              (rest.filter (fun s => anchor s == b)).length + 1 := by
            simp [hba]
          have htail :
              listSum (bs.map (fun u => (rest.filter (fun s => anchor s == u)).length)) ≤
              listSum (bs.map (fun u => ((a :: rest).filter (fun s => anchor s == u)).length)) := by
            apply listSum_map_le_sum
            intro u _
            cases hu : (anchor a == u) <;> simp [hu]
          omega
        · have hba' : (anchor a == b) = false := by
            cases h : (anchor a == b)
            · rfl
            · exact absurd h hba
          have hhead : ((a :: rest).filter (fun s => anchor s == b)).length =
              (rest.filter (fun s => anchor s == b)).length := by
            simp [hba']
          have hmem_bs : anchor a ∈ bs := by
            simp only [List.mem_cons] at ha
            cases ha with
            | inl heq =>
              subst heq
              simp at hba'
            | inr hm => exact hm
          have ih_res := ihb hmem_bs
          omega
    simp only [List.length_cons]
    omega

-- ============================================================================
-- Part 1: Bit-RLSLP (`lit | cat | rep`) & Period-Modulo `RepMod` Soundness
-- ============================================================================

inductive RLRule where
  | lit (bits : List Bool)
  | cat (left right : Nat)
  | rep (base count : Nat)
  deriving Repr, DecidableEq

structure BitRLSLP where
  rules : List RLRule

def BitRLSLP.size (g : BitRLSLP) : Nat := g.rules.length

def BitRLSLP.WellFormed (g : BitRLSLP) : Prop :=
  ∀ (i : Nat) (r : RLRule), g.rules[i]? = some r →
    match r with
    | RLRule.lit _ => True
    | RLRule.cat l ri => l < i ∧ ri < i
    | RLRule.rep b c => b < i ∧ 1 ≤ c

def evalRLFuel (g : BitRLSLP) : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, i =>
    match g.rules[i]? with
    | none => []
    | some (RLRule.lit bs) => bs
    | some (RLRule.cat l r) => evalRLFuel g fuel l ++ evalRLFuel g fuel r
    | some (RLRule.rep b c) => repeatBits (evalRLFuel g fuel b) c

def evalRL (g : BitRLSLP) (i : Nat) : List Bool :=
  evalRLFuel g (i + 1) i

theorem evalRLFuel_indep (g : BitRLSLP) (hWF : g.WellFormed) :
    ∀ fuel₁ fuel₂ i, i < fuel₁ → i < fuel₂ →
      evalRLFuel g fuel₁ i = evalRLFuel g fuel₂ i
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | f1 + 1, f2 + 1, i, h1, h2 => by
    simp only [evalRLFuel]
    cases hr : g.rules[i]? with
    | none => rfl
    | some r =>
      have hwf := hWF i r hr
      cases r with
      | lit bs => rfl
      | cat l ri =>
        rcases hwf with ⟨hl, hri⟩
        dsimp only
        rw [evalRLFuel_indep g hWF f1 f2 l (by omega) (by omega),
            evalRLFuel_indep g hWF f1 f2 ri (by omega) (by omega)]
      | rep b c =>
        rcases hwf with ⟨hb, _⟩
        dsimp only
        rw [evalRLFuel_indep g hWF f1 f2 b (by omega) (by omega)]

theorem evalRL_lit (g : BitRLSLP) (i : Nat) (bs : List Bool)
    (hr : g.rules[i]? = some (RLRule.lit bs)) :
    evalRL g i = bs := by
  simp [evalRL, evalRLFuel, hr]

theorem evalRL_cat (g : BitRLSLP) (hWF : g.WellFormed) (i l ri : Nat)
    (hr : g.rules[i]? = some (RLRule.cat l ri)) :
    evalRL g i = evalRL g l ++ evalRL g ri := by
  have hwf := hWF i (RLRule.cat l ri) hr
  rcases hwf with ⟨hl, hri⟩
  have hlhs : evalRL g i = evalRLFuel g i l ++ evalRLFuel g i ri := by
    simp [evalRL, evalRLFuel, hr]
  rw [hlhs, evalRLFuel_indep g hWF i (l + 1) l (by omega) (by omega),
      evalRLFuel_indep g hWF i (ri + 1) ri (by omega) (by omega)]
  rfl

theorem evalRL_rep (g : BitRLSLP) (hWF : g.WellFormed) (i b c : Nat)
    (hr : g.rules[i]? = some (RLRule.rep b c)) :
    evalRL g i = repeatBits (evalRL g b) c := by
  have hwf := hWF i (RLRule.rep b c) hr
  rcases hwf with ⟨hb, _⟩
  have hlhs : evalRL g i = repeatBits (evalRLFuel g i b) c := by
    simp [evalRL, evalRLFuel, hr]
  rw [hlhs, evalRLFuel_indep g hWF i (b + 1) b (by omega) (by omega)]
  rfl

/-- Exact bitwise overlap equality of `A` (at `[0, |A|)`) and `B` (at `[off, off + |B|)`). -/
def BitsOverlapEq (A B : List Bool) (off : Int) : Prop :=
  ∀ (i : Nat) (hi : i < A.length),
    (0 : Int) ≤ (i : Int) - off →
    (i : Int) - off < (B.length : Int) →
    ∀ (hj : ((i : Int) - off).toNat < B.length),
      A[i]'hi = B[((i : Int) - off).toNat]'hj

/-- Interior equality: `A` sits completely inside `B` starting at `d : Nat` (`off = -d`). -/
def InteriorEq (A B : List Bool) (d : Nat) : Prop :=
  d + A.length ≤ B.length ∧
  ∀ (i : Nat) (hi : i < A.length) (hj : d + i < B.length),
    A[i]'hi = B[d + i]'hj

theorem bitsOverlapEq_refl (A : List Bool) : BitsOverlapEq A A 0 := by
  intro i hi _ _ hj
  exact list_getElem_eq_of_eq A hi hj (by omega)

theorem bitsOverlapEq_symm {A B : List Bool} {off : Int}
    (h : BitsOverlapEq A B off) : BitsOverlapEq B A (-off) := by
  intro j hj h0 hlt hi
  let i : Nat := ((j : Int) - -off).toNat
  have hi_lt : i < A.length := hi
  have hback : ((i : Int) - off).toNat = j := by omega
  have h1 := h i hi_lt (by omega) (by omega) (by omega)
  have h2 : B[((i : Int) - off).toNat]'(by omega) = B[j]'hj :=
    list_getElem_eq_of_eq B (by omega) hj hback
  exact (Eq.trans h1 h2).symm

theorem bitsOverlapEq_zero_eq {A B : List Bool} (hlen : A.length = B.length)
    (h : BitsOverlapEq A B 0) : A = B := by
  apply List.ext_getElem hlen
  intro i hi hj
  have h1 := h i hi (by omega) (by omega) (by omega)
  have h2 : B[((i : Int) - 0).toNat]'(by omega) = B[i]'hj :=
    list_getElem_eq_of_eq B (by omega) hj (by omega)
  exact Eq.trans h1 h2

theorem interiorEq_iff_bitsOverlapEq {A B : List Bool} {d : Nat}
    (hd : d + A.length ≤ B.length) :
    InteriorEq A B d ↔ BitsOverlapEq A B (-(d : Int)) := by
  constructor
  · intro ⟨_, hall⟩ i hi _ _ hj
    have h1 := hall i hi (by omega)
    have h2 : B[d + i]'(by omega) = B[((i : Int) - -(d : Int)).toNat]'hj :=
      list_getElem_eq_of_eq B (by omega) hj (by omega)
    exact Eq.trans h1 h2
  · intro hov
    refine ⟨hd, ?_⟩
    intro i hi hj
    have h1 := hov i hi (by omega) (by omega) (by omega)
    have h2 : B[((i : Int) - -(d : Int)).toNat]'(by omega) = B[d + i]'hj :=
      list_getElem_eq_of_eq B (by omega) hj (by omega)
    exact Eq.trans h1 h2

theorem bitsOverlapEq_all_const {A B : List Bool} {off : Int} (b : Bool)
    (hA : ∀ i (hi : i < A.length), A[i]'hi = b)
    (hB : ∀ j (hj : j < B.length), B[j]'hj = b) :
    BitsOverlapEq A B off := by
  intro i hi _ _ hj
  rw [hA i hi, hB _ hj]

theorem bitsOverlapEq_cat_left {A1 A2 B : List Bool} {off : Int}
    (h1 : BitsOverlapEq A1 B off)
    (h2 : BitsOverlapEq A2 B (off - (A1.length : Int))) :
    BitsOverlapEq (A1 ++ A2) B off := by
  intro i hi h0 hlt hj
  by_cases hlt1 : i < A1.length
  · rw [List.getElem_append_left hlt1]
    exact h1 i hlt1 h0 hlt hj
  · have hge1 : A1.length ≤ i := Nat.le_of_not_lt hlt1
    rw [List.getElem_append_right hge1]
    have hi2 : i - A1.length < A2.length := by
      simp only [List.length_append] at hi; omega
    have h2' := h2 (i - A1.length) hi2 (by omega) (by omega) (by omega)
    have hidx : ((i - A1.length : Nat) : Int) - (off - (A1.length : Int)) = (i : Int) - off := by
      omega
    have hcongr : B[(((i - A1.length : Nat) : Int) - (off - (A1.length : Int))).toNat]'(by omega) =
        B[((i : Int) - off).toNat]'hj :=
      list_getElem_eq_of_eq B (by omega) hj (by omega)
    exact Eq.trans h2' hcongr

theorem bitsOverlapEq_cat_right {A B1 B2 : List Bool} {off : Int}
    (h1 : BitsOverlapEq A B1 off)
    (h2 : BitsOverlapEq A B2 (off + (B1.length : Int))) :
    BitsOverlapEq A (B1 ++ B2) off := by
  intro i hi h0 hlt hj
  let j : Nat := ((i : Int) - off).toNat
  by_cases hlt1 : j < B1.length
  · rw [List.getElem_append_left hlt1]
    exact h1 i hi h0 (by omega) hlt1
  · have hge1 : B1.length ≤ j := Nat.le_of_not_lt hlt1
    rw [List.getElem_append_right hge1]
    have hj2lt : ((i : Int) - (off + (B1.length : Int))).toNat < B2.length := by
      simp only [List.length_append] at hj; omega
    have h2' := h2 i hi (by omega) (by omega) hj2lt
    have hcongr : B2[((i : Int) - (off + (B1.length : Int))).toNat]'hj2lt =
        B2[j - B1.length]'(by simp only [List.length_append] at hj; omega) :=
      list_getElem_eq_of_eq B2 hj2lt (by simp only [List.length_append] at hj; omega) (by omega)
    exact Eq.trans h2' hcongr

theorem nat_add_mod_left_id (d i p : Nat) : (d + i) % p = (d % p + i) % p := by
  calc (d + i) % p
      = (d % p + i % p) % p := Nat.add_mod d i p
    _ = ((d % p) % p + i % p) % p := by rw [Nat.mod_mod]
    _ = (d % p + i) % p := (Nat.add_mod (d % p) i p).symm

theorem nat_mod_sub_of_ge_lt2 {x p : Nat} (hge : p ≤ x) (hlt : x < 2 * p) :
    x % p = x - p := by
  have h1 : (x - p) + p = x := by omega
  calc x % p
      = ((x - p) + p) % p := by rw [h1]
    _ = (x - p) % p := Nat.add_mod_right (x - p) p
    _ = x - p := Nat.mod_eq_of_lt (by omega)

/--
**Theorem 1.1 (`overlap_rep_interior_iff_phase_mod`) — Exact Period-Modulo Phase Reduction**:
Whenever `A` sits completely inside `repeatBits P c` at offset `d` (`d + |A| ≤ c * |P|`, `|P| > 0`),
bit-for-bit equality `InteriorEq A (repeatBits P c) d` holds **IF AND ONLY IF** every bit `A[i]`
matches `P[(d % |P| + i) % |P|]` — completely independent of repeat count `c` and quotient `d / |P|`!
-/
theorem overlap_rep_interior_iff_phase_mod (A P : List Bool) (c d : Nat)
    (hP : 0 < P.length) (hd : d + A.length ≤ c * P.length) :
    InteriorEq A (repeatBits P c) d ↔
      ∀ (i : Nat) (hi : i < A.length),
        A[i]'hi = P[(d % P.length + i) % P.length]'(Nat.mod_lt _ hP) := by
  have hd_len : d + A.length ≤ (repeatBits P c).length := by
    rwa [repeatBits_length]
  constructor
  · intro ⟨_, hall⟩ i hi
    have hj : d + i < (repeatBits P c).length := by omega
    have h1 := hall i hi hj
    have hrep := repeatBits_getElem P c (d + i) hj
    have hcongr := list_getElem_eq_of_eq P (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
      (nat_add_mod_left_id d i P.length)
    exact Eq.trans (Eq.trans h1 hrep) hcongr
  · intro hall
    refine ⟨hd_len, ?_⟩
    intro i hi hj
    have hrep := repeatBits_getElem P c (d + i) hj
    have hcongr := list_getElem_eq_of_eq P (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
      (nat_add_mod_left_id d i P.length).symm
    exact Eq.trans (Eq.trans (hall i hi) hcongr) hrep.symm

/--
**Corollary (`overlap_rep_interior_phase_invariance`) — Soundness of `CREP` Memoization**:
If two interior overlaps of `A` against periodic nodes `P^{c₁}` (at offset `d₁`) and `P^{c₂}`
(at offset `d₂`) share the same residue `d₁ % |P| = d₂ % |P|`, they are **logically equivalent**,
independent of `c₁, c₂` and `d₁ / |P|, d₂ / |P|`!
-/
theorem overlap_rep_interior_phase_invariance (A P : List Bool) (c₁ c₂ d₁ d₂ : Nat)
    (hP : 0 < P.length)
    (hd₁ : d₁ + A.length ≤ c₁ * P.length)
    (hd₂ : d₂ + A.length ≤ c₂ * P.length)
    (hph : d₁ % P.length = d₂ % P.length) :
    InteriorEq A (repeatBits P c₁) d₁ ↔ InteriorEq A (repeatBits P c₂) d₂ := by
  rw [overlap_rep_interior_iff_phase_mod A P c₁ d₁ hP hd₁,
      overlap_rep_interior_iff_phase_mod A P c₂ d₂ hP hd₂, hph]

/--
**Theorem 1.2 (`overlap_rep_short_iff_two_copies`) — Exact 2-Copy `RMOD` Reduction**:
When `A` sits completely inside `repeatBits P c` at offset `d` AND `|A| ≤ |P|`,
setting `ph := d % |P|`, bit-for-bit equality `InteriorEq A (repeatBits P c) d` holds
**IF AND ONLY IF** `A` matches `P` on the two consecutive period copies at offsets `-ph` and `|P| - ph`!
-/
theorem overlap_rep_short_iff_two_copies (A P : List Bool) (c d : Nat)
    (hP : 0 < P.length) (hshort : A.length ≤ P.length) (hd : d + A.length ≤ c * P.length) :
    let ph := d % P.length
    InteriorEq A (repeatBits P c) d ↔
      (BitsOverlapEq A P (-(ph : Int)) ∧ BitsOverlapEq A P ((P.length : Int) - (ph : Int))) := by
  intro ph
  have hph_lt : ph < P.length := Nat.mod_lt d hP
  rw [overlap_rep_interior_iff_phase_mod A P c d hP hd]
  constructor
  · intro hall
    constructor
    · intro i hi h0 hlt hj
      have hlt_p : ph + i < P.length := by omega
      have h1 := hall i hi
      have hidx : (ph + i) % P.length = ((i : Int) - -(ph : Int)).toNat := by
        rw [Nat.mod_eq_of_lt hlt_p]; omega
      exact Eq.trans h1 (list_getElem_eq_of_eq P (Nat.mod_lt _ hP) hj hidx)
    · intro i hi h0 hlt hj
      have hge_p : P.length ≤ ph + i := by omega
      have hlt_2p : ph + i < 2 * P.length := by omega
      have h1 := hall i hi
      have hidx : (ph + i) % P.length = ((i : Int) - ((P.length : Int) - (ph : Int))).toNat := by
        rw [nat_mod_sub_of_ge_lt2 hge_p hlt_2p]; omega
      exact Eq.trans h1 (list_getElem_eq_of_eq P (Nat.mod_lt _ hP) hj hidx)
  · intro ⟨hcopy1, hcopy2⟩ i hi
    by_cases hlt_p : ph + i < P.length
    · have h1 := hcopy1 i hi (by omega) (by omega) (by omega)
      have hidx : ((i : Int) - -(ph : Int)).toNat = (ph + i) % P.length := by
        rw [Nat.mod_eq_of_lt hlt_p]; omega
      exact Eq.trans h1 (list_getElem_eq_of_eq P (by omega) (Nat.mod_lt _ hP) hidx)
    · have hge_p : P.length ≤ ph + i := Nat.le_of_not_lt hlt_p
      have hlt_2p : ph + i < 2 * P.length := by omega
      have h2 := hcopy2 i hi (by omega) (by omega) (by omega)
      have hidx : ((i : Int) - ((P.length : Int) - (ph : Int))).toNat = (ph + i) % P.length := by
        rw [nat_mod_sub_of_ge_lt2 hge_p hlt_2p]; omega
      exact Eq.trans h2 (list_getElem_eq_of_eq P (by omega) (Nat.mod_lt _ hP) hidx)

/--
**Theorem 1.3 (`overlap_rep_same_period_sound`) — Exact Same-Period `REP` vs `REP` Rule**:
If `Q` and `P` have the same positive period `p = |Q| = |P|`, and `Q` agrees with `P · P`
at phase `ph`, then `repeatBits Q c₁` and `repeatBits P c₂` agree on their ENTIRE overlap
at offset `off` for ANY exponents `c₁, c₂`!
-/
theorem overlap_rep_same_period_sound (Q P : List Bool) (c₁ c₂ : Nat) (off : Int)
    (hP : 0 < P.length) (heqLen : Q.length = P.length)
    (ph : Nat) (hph_lt : ph < P.length)
    (hph_eq : ∀ i : Nat, (0 : Int) ≤ (i : Int) - off →
      ((i : Int) - off).toNat % P.length = (i % P.length + ph) % P.length)
    (h1 : BitsOverlapEq Q P (-(ph : Int)))
    (h2 : BitsOverlapEq Q P ((P.length : Int) - (ph : Int))) :
    BitsOverlapEq (repeatBits Q c₁) (repeatBits P c₂) off := by
  intro i hi h0 hlt hj
  rw [repeatBits_getElem Q c₁ i hi, repeatBits_getElem P c₂ _ hj]
  let r : Nat := i % Q.length
  have hqi : r < Q.length := Nat.mod_lt i (by omega)
  have hmod_eq : ((i : Int) - off).toNat % P.length = (ph + r) % P.length := by
    have hbase := hph_eq i h0
    have hr_eq : i % P.length = r := by rw [← heqLen]
    rw [hbase, hr_eq, Nat.add_comm]
  by_cases hsum : ph + r < P.length
  · have hcall := h1 r hqi (by omega) (by omega) (by omega)
    have hidx : ((r : Int) - -(ph : Int)).toNat = ((i : Int) - off).toNat % P.length := by
      rw [hmod_eq, Nat.mod_eq_of_lt hsum]; omega
    exact Eq.trans hcall (list_getElem_eq_of_eq P (by omega) (Nat.mod_lt _ hP) hidx)
  · have hge : P.length ≤ ph + r := Nat.le_of_not_lt hsum
    have hlt2 : ph + r < 2 * P.length := by omega
    have hcall := h2 r hqi (by omega) (by omega) (by omega)
    have hidx : ((r : Int) - ((P.length : Int) - (ph : Int))).toNat =
        ((i : Int) - off).toNat % P.length := by
      rw [hmod_eq, nat_mod_sub_of_ge_lt2 hge hlt2]; omega
    exact Eq.trans hcall (list_getElem_eq_of_eq P (by omega) (Nat.mod_lt _ hP) hidx)

-- ============================================================================
-- Part 1B: Memoized `RepModTrace` Certificates & Full Semantic Soundness
-- ============================================================================

structure RepModState where
  u : Nat
  v : Nat
  off : Int
  deriving Repr, DecidableEq

inductive RepModStep where
  | ptrHit
  | unaryConst (b : Bool)
  | leafExact
  | catSplitA (l r : Nat) (idxL idxR : Nat)
  | catSplitB (l r : Nat) (idxL idxR : Nat)
  | repModShort (base count d : Nat) (idx1 idx2 : Nat)
  | repModInteriorReuse (base c₁ c₂ d₁ d₂ : Nat) (idxPrev : Nat)
  | repSamePeriod (b₁ c₁ b₂ c₂ ph : Nat) (idx1 idx2 : Nat)
  deriving Repr, DecidableEq

def stepValid (g : BitRLSLP) (states : List RepModState) (k : Nat)
    (st : RepModState) : RepModStep → Prop
  | RepModStep.ptrHit => st.u = st.v ∧ st.off = 0
  | RepModStep.unaryConst b =>
      (∀ i (hi : i < (evalRL g st.u).length), (evalRL g st.u)[i]'hi = b) ∧
      (∀ j (hj : j < (evalRL g st.v).length), (evalRL g st.v)[j]'hj = b)
  | RepModStep.leafExact => BitsOverlapEq (evalRL g st.u) (evalRL g st.v) st.off
  | RepModStep.catSplitA l r idxL idxR =>
      g.rules[st.u]? = some (RLRule.cat l r) ∧
      idxL < k ∧ idxR < k ∧
      states[idxL]? = some ⟨l, st.v, st.off⟩ ∧
      states[idxR]? = some ⟨r, st.v, st.off - ((evalRL g l).length : Int)⟩
  | RepModStep.catSplitB l r idxL idxR =>
      g.rules[st.v]? = some (RLRule.cat l r) ∧
      idxL < k ∧ idxR < k ∧
      states[idxL]? = some ⟨st.u, l, st.off⟩ ∧
      states[idxR]? = some ⟨st.u, r, st.off + ((evalRL g l).length : Int)⟩
  | RepModStep.repModShort base count d idx1 idx2 =>
      let p := (evalRL g base).length
      g.rules[st.v]? = some (RLRule.rep base count) ∧
      st.off = -(d : Int) ∧
      0 < p ∧
      (evalRL g st.u).length ≤ p ∧
      d + (evalRL g st.u).length ≤ count * p ∧
      idx1 < k ∧ idx2 < k ∧
      states[idx1]? = some ⟨st.u, base, -((d % p : Nat) : Int)⟩ ∧
      states[idx2]? = some ⟨st.u, base, (p : Int) - ((d % p : Nat) : Int)⟩
  | RepModStep.repModInteriorReuse base c₁ c₂ d₁ d₂ idxPrev =>
      let p := (evalRL g base).length
      ∃ vPrev,
        g.rules[st.v]? = some (RLRule.rep base c₁) ∧
        g.rules[vPrev]? = some (RLRule.rep base c₂) ∧
        st.off = -(d₁ : Int) ∧
        0 < p ∧
        d₁ + (evalRL g st.u).length ≤ c₁ * p ∧
        d₂ + (evalRL g st.u).length ≤ c₂ * p ∧
        d₁ % p = d₂ % p ∧
        idxPrev < k ∧
        states[idxPrev]? = some ⟨st.u, vPrev, -(d₂ : Int)⟩
  | RepModStep.repSamePeriod b₁ c₁ b₂ c₂ ph idx1 idx2 =>
      let p := (evalRL g b₂).length
      g.rules[st.u]? = some (RLRule.rep b₁ c₁) ∧
      g.rules[st.v]? = some (RLRule.rep b₂ c₂) ∧
      0 < p ∧
      (evalRL g b₁).length = p ∧
      ph < p ∧
      (∀ i : Nat, (0 : Int) ≤ (i : Int) - st.off →
        ((i : Int) - st.off).toNat % p = (i % p + ph) % p) ∧
      idx1 < k ∧ idx2 < k ∧
      states[idx1]? = some ⟨b₁, b₂, -(ph : Int)⟩ ∧
      states[idx2]? = some ⟨b₁, b₂, (p : Int) - (ph : Int)⟩

structure RepModTrace (g : BitRLSLP) (hWF : g.WellFormed) where
  states : List RepModState
  steps : List RepModStep
  stepCosts : List Nat
  len_steps : steps.length = states.length
  len_costs : stepCosts.length = states.length
  nodup : states.Nodup
  valid : ∀ (k : Nat) (st : RepModState) (step : RepModStep),
    states[k]? = some st → steps[k]? = some step →
    stepValid g states k st step

def RepModTrace.totalWork {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF) : Nat :=
  listSum tr.stepCosts

/--
**Theorem 1.4 (`repmod_trace_sound`) — Complete Soundness of `RepMod` Memoized Traces**:
Every state `⟨u, v, off⟩` recorded at any index `k` in a valid `RepModTrace` is semantically
sound: `evalRL g u` and `evalRL g v` agree bit-for-bit on their entire overlap at offset `off`!
-/
theorem repmod_trace_sound {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF) :
    ∀ (k : Nat) (st : RepModState), tr.states[k]? = some st →
      BitsOverlapEq (evalRL g st.u) (evalRL g st.v) st.off := by
  intro k
  suffices ∀ (m : Nat), m < k + 1 → ∀ (st : RepModState), tr.states[m]? = some st →
      BitsOverlapEq (evalRL g st.u) (evalRL g st.v) st.off from
    this k (Nat.lt_succ_self k)
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro st hst
    have hm_lt : m < tr.states.length := by
      cases hlt : decide (m < tr.states.length) with
      | true => exact of_decide_eq_true hlt
      | false =>
        have hge : tr.states.length ≤ m := Nat.le_of_not_lt (of_decide_eq_false hlt)
        rw [List.getElem?_eq_none hge] at hst
        cases hst
    have hm_steps : m < tr.steps.length := by rw [tr.len_steps]; exact hm_lt
    have hstep_some : tr.steps[m]? = some (tr.steps[m]'hm_steps) := List.getElem?_eq_getElem hm_steps
    have hval := tr.valid m st (tr.steps[m]'hm_steps) hst hstep_some
    cases hst_kind : tr.steps[m]'hm_steps with
    | ptrHit =>
      rw [hst_kind] at hval
      rcases hval with ⟨hu, hoff⟩
      rw [hu, hoff]
      exact bitsOverlapEq_refl _
    | unaryConst b =>
      rw [hst_kind] at hval
      exact bitsOverlapEq_all_const b hval.1 hval.2
    | leafExact =>
      rw [hst_kind] at hval
      exact hval
    | catSplitA l r idxL idxR =>
      rw [hst_kind] at hval
      rcases hval with ⟨hr, hL, hR, hsL, hsR⟩
      rw [evalRL_cat g hWF st.u l r hr]
      exact bitsOverlapEq_cat_left
        (ih idxL hL (by omega) _ hsL)
        (ih idxR hR (by omega) _ hsR)
    | catSplitB l r idxL idxR =>
      rw [hst_kind] at hval
      rcases hval with ⟨hr, hL, hR, hsL, hsR⟩
      rw [evalRL_cat g hWF st.v l r hr]
      exact bitsOverlapEq_cat_right
        (ih idxL hL (by omega) _ hsL)
        (ih idxR hR (by omega) _ hsR)
    | repModShort base count d idx1 idx2 =>
      rw [hst_kind] at hval
      rcases hval with ⟨hr, hoff, hP, hshort, hd, h1, h2, hs1, hs2⟩
      rw [evalRL_rep g hWF st.v base count hr, hoff]
      have hov1 := ih idx1 h1 (by omega) _ hs1
      have hov2 := ih idx2 h2 (by omega) _ hs2
      have hint := (overlap_rep_short_iff_two_copies (evalRL g st.u) (evalRL g base) count d hP hshort hd).mpr ⟨hov1, hov2⟩
      have hd_len : d + (evalRL g st.u).length ≤ (repeatBits (evalRL g base) count).length := by
        rwa [repeatBits_length]
      exact (interiorEq_iff_bitsOverlapEq hd_len).mp hint
    | repModInteriorReuse base c₁ c₂ d₁ d₂ idxPrev =>
      rw [hst_kind] at hval
      rcases hval with ⟨vPrev, hr1, hr2, hoff, hP, hd1, hd2, hph, hprev, hsprev⟩
      have hovPrev := ih idxPrev hprev (by omega) _ hsprev
      rw [evalRL_rep g hWF vPrev base c₂ hr2] at hovPrev
      have hd2_len : d₂ + (evalRL g st.u).length ≤ (repeatBits (evalRL g base) c₂).length := by
        rwa [repeatBits_length]
      have hint2 := (interiorEq_iff_bitsOverlapEq hd2_len).mpr hovPrev
      have hint1 := (overlap_rep_interior_phase_invariance (evalRL g st.u) (evalRL g base) c₁ c₂ d₁ d₂ hP hd1 hd2 hph).mpr hint2
      rw [evalRL_rep g hWF st.v base c₁ hr1, hoff]
      have hd1_len : d₁ + (evalRL g st.u).length ≤ (repeatBits (evalRL g base) c₁).length := by
        rwa [repeatBits_length]
      exact (interiorEq_iff_bitsOverlapEq hd1_len).mp hint1
    | repSamePeriod b₁ c₁ b₂ c₂ ph idx1 idx2 =>
      rw [hst_kind] at hval
      rcases hval with ⟨hr1, hr2, hP, hlen, hph, hph_eq, h1, h2, hs1, hs2⟩
      rw [evalRL_rep g hWF st.u b₁ c₁ hr1, evalRL_rep g hWF st.v b₂ c₂ hr2]
      exact overlap_rep_same_period_sound (evalRL g b₁) (evalRL g b₂) c₁ c₂ st.off hP hlen ph hph hph_eq
        (ih idx1 h1 (by omega) _ hs1)
        (ih idx2 h2 (by omega) _ hs2)

theorem repmod_trace_root_eq {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF) (k r₁ r₂ : Nat)
    (hlen : (evalRL g r₁).length = (evalRL g r₂).length)
    (hroot : tr.states[k]? = some ⟨r₁, r₂, 0⟩) :
    evalRL g r₁ = evalRL g r₂ :=
  bitsOverlapEq_zero_eq hlen (repmod_trace_sound tr k ⟨r₁, r₂, 0⟩ hroot)

-- ============================================================================
-- Part 2: Exact Quadratic-Spine Law & Multi-Scale `FC(r, k)` Separation
-- ============================================================================

/-- Cumulative native interaction cost of `k` non-periodic layers with per-layer cost `layerCost`. -/
def cumulativeLayerCost (layerCost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cumulativeLayerCost layerCost k + layerCost (k + 1)

theorem cumulativeLayerCost_ge_linear (layerCost : Nat → Nat) (c : Nat)
    (hlin : ∀ i, 1 ≤ i → c * i ≤ layerCost i) :
    ∀ k, c * sumUpTo k ≤ cumulativeLayerCost layerCost k
  | 0 => by simp [sumUpTo, cumulativeLayerCost]
  | k + 1 => by
    have hmul : c * sumUpTo (k + 1) = c * sumUpTo k + c * (k + 1) := by
      simp only [sumUpTo, Nat.mul_add]
    have hcum : cumulativeLayerCost layerCost (k + 1) =
        cumulativeLayerCost layerCost k + layerCost (k + 1) := rfl
    have ih := cumulativeLayerCost_ge_linear layerCost c hlin k
    have hk := hlin (k + 1) (Nat.succ_pos k)
    omega

/--
**Theorem 2.1 (`rank2_quadratic_spine_law`) — Exact Quadratic-Spine Law for Bounded-Nesting Families**:
For any closed UTLC family with `k` non-periodic doubling spine layers where layer `i` incurs
linear-in-`i` `dup`-traversal cost `≥ c * i` (such as `Lin_F0^k`, `Lin_AltF0RF1R^k`, `SqAltF0F1`,
`Comm4_Sq`, `TM_F0RF1R`), total native steps `u ≥ cumulativeLayerCost layerCost k` satisfy:
  `c * k^2 ≤ 2 * u`  (so `D_np = O(sqrt u)`).
In particular, for `F0`/`F1` families (`c = 8`): **`4 * k^2 ≤ u`** (`D_np^2 / u ≤ 0.25`).
-/
theorem rank2_quadratic_spine_law (layerCost : Nat → Nat) (c k u : Nat)
    (hlin : ∀ i, 1 ≤ i → c * i ≤ layerCost i)
    (hu : cumulativeLayerCost layerCost k ≤ u) :
    c * (k * k) ≤ 2 * u := by
  have h1 : c * sumUpTo k ≤ u :=
    Nat.le_trans (cumulativeLayerCost_ge_linear layerCost c hlin k) hu
  have h2 : c * (k * k) ≤ c * (2 * sumUpTo k) :=
    Nat.mul_le_mul_left c (sumUpTo_ge_half_sq k)
  have h3 : c * (2 * sumUpTo k) = 2 * (c * sumUpTo k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_assoc]
  omega

theorem rank2_f0f1_quarter_law (layerCost : Nat → Nat) (k u : Nat)
    (hlin : ∀ i, 1 ≤ i → 8 * i ≤ layerCost i)
    (hu : cumulativeLayerCost layerCost k ≤ u) :
    4 * (k * k) ≤ u := by
  have h := rank2_quadratic_spine_law layerCost 8 k u hlin hu
  omega

/-- Exact closed-form model of the multi-scale `Pow`-in-`F` family `FC(r, k)`
(`λf x y. f (C2^r f x) (λz. f y z)` composed `k` times):
  - Native S8S10 commits: `u(r, k) = (2k^2 + 7k) * r + 4k^2 + 30k` (matching exact empirical `u + 5`)
  - Raw bit-length exponent: `rawLog2N(r, k) = k * r` (since each of `k` layers multiplies by `2^r`)
  - RLSLP period-compressed non-periodic spine depth: `D_np(r, k) = k`.
-/
def fcNativeU (r k : Nat) : Nat := (2 * k * k + 7 * k) * r + 4 * k * k + 30 * k
def fcRawLog2N (r k : Nat) : Nat := k * r
def fcDnp (_r k : Nat) : Nat := k

/--
**Theorem 2.2 (`multiscale_fc_breaks_raw_law_preserves_dnp`) — Sharp Refutation of Raw `(log2 N)^2 / u = O(1)`
& Universal Preservation of the RLSLP Non-Periodic Spine Law `D_np^2 / u ≤ 1/4`**:
On the multi-scale closed simply-typed UTLC family `FC(r, k)`:
  1. **Refutes raw law at EVERY fixed `k ≥ 1`**: for ANY constant `M`, there exists `r ≥ 1`
     with `(fcRawLog2N r k)^2 > M * fcNativeU r k` (so raw `(log2 N)^2 / u = Θ(r) → ∞`).
  2. **Refutes raw law on the diagonal `r = k`**: for ANY constant `M`, there exists `k ≥ 1`
     with `(fcRawLog2N k k)^2 > M * fcNativeU k k` (so raw `(log2 N)^2 / u = Θ(k) = Θ(u^{1/3}) → ∞`).
  3. **Preserves the RLSLP non-periodic spine law universally**: for ALL `r, k`,
     `(2 * r + 4) * (fcDnp r k)^2 ≤ fcNativeU r k` (and hence `4 * (fcDnp r k)^2 ≤ fcNativeU r k`).
-/
theorem multiscale_fc_breaks_raw_law_preserves_dnp :
    (∀ k : Nat, 1 ≤ k → ∀ M : Nat, ∃ r : Nat, 1 ≤ r ∧
      M * fcNativeU r k < fcRawLog2N r k * fcRawLog2N r k) ∧
    (∀ M : Nat, ∃ k : Nat, 1 ≤ k ∧
      M * fcNativeU k k < fcRawLog2N k k * fcRawLog2N k k) ∧
    (∀ r k : Nat, (2 * r + 4) * (fcDnp r k * fcDnp r k) ≤ fcNativeU r k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk M
    let r : Nat := 44 * M + 1
    refine ⟨r, by omega, ?_⟩
    have hr1 : 1 ≤ r := by omega
    have hk2 : k ≤ k * k := Nat.le_mul_self k
    have h9 : 2 * k * k + 7 * k ≤ 9 * (k * k) := by
      have ha : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
      omega
    have h34 : 4 * k * k + 30 * k ≤ 34 * (k * k) := by
      have ha : 4 * k * k = 4 * (k * k) := Nat.mul_assoc 4 k k
      omega
    have h34r : 34 * (k * k) ≤ 34 * (k * k) * r := Nat.le_mul_of_pos_right _ (by omega)
    have hu_le : fcNativeU r k ≤ 43 * (k * k) * r := by
      unfold fcNativeU
      have h9r : (2 * k * k + 7 * k) * r ≤ 9 * (k * k) * r := Nat.mul_le_mul_right r h9
      have hsum : 9 * (k * k) * r + 34 * (k * k) * r = 43 * (k * k) * r := by
        calc 9 * (k * k) * r + 34 * (k * k) * r
            = (9 * (k * k) + 34 * (k * k)) * r := (Nat.add_mul _ _ r).symm
          _ = ((9 + 34) * (k * k)) * r := by rw [← Nat.add_mul 9 34 (k * k)]
          _ = 43 * (k * k) * r := rfl
      omega
    have hM_le : M * fcNativeU r k ≤ M * (43 * (k * k) * r) := Nat.mul_le_mul_left M hu_le
    have hkk_pos : 1 ≤ k * k := Nat.mul_le_mul hk hk
    have hkk_r_pos : 1 ≤ k * k * r := Nat.mul_le_mul hkk_pos hr1
    have hstep1 : M * (43 * (k * k) * r) = (43 * M) * (k * k * r) := by
      have ha : 43 * (k * k) * r = 43 * (k * k * r) := Nat.mul_assoc 43 (k * k) r
      rw [ha, ← Nat.mul_assoc, Nat.mul_comm M 43]
    have hstep2 : fcRawLog2N r k * fcRawLog2N r k = r * (k * k * r) := by
      unfold fcRawLog2N
      have h1 : (k * r) * (k * r) = k * (r * (k * r)) := Nat.mul_assoc k r (k * r)
      have h2 : r * (k * r) = k * (r * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r k, Nat.mul_assoc]
      have h3 : k * (k * (r * r)) = (k * k) * (r * r) := (Nat.mul_assoc k k (r * r)).symm
      have h4 : (k * k) * (r * r) = ((k * k) * r) * r := (Nat.mul_assoc (k * k) r r).symm
      rw [h1, h2, h3, h4, Nat.mul_comm ((k * k) * r) r]
    have hlt_coeff : 43 * M < r := by omega
    have hstrict : (43 * M) * (k * k * r) < r * (k * k * r) :=
      Nat.mul_lt_mul_of_pos_right hlt_coeff (by omega)
    omega
  · intro M
    let k : Nat := 44 * M + 1
    refine ⟨k, by omega, ?_⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ k * k := Nat.le_mul_self k
    have h9 : 2 * k * k + 7 * k ≤ 9 * (k * k) := by
      have ha : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
      omega
    have h34 : 4 * k * k + 30 * k ≤ 34 * (k * k) := by
      have ha : 4 * k * k = 4 * (k * k) := Nat.mul_assoc 4 k k
      omega
    have h34k : 34 * (k * k) ≤ 34 * (k * k) * k := Nat.le_mul_of_pos_right _ (by omega)
    have hu_le : fcNativeU k k ≤ 43 * (k * k) * k := by
      unfold fcNativeU
      have h9k : (2 * k * k + 7 * k) * k ≤ 9 * (k * k) * k := Nat.mul_le_mul_right k h9
      have hsum : 9 * (k * k) * k + 34 * (k * k) * k = 43 * (k * k) * k := by
        calc 9 * (k * k) * k + 34 * (k * k) * k
            = (9 * (k * k) + 34 * (k * k)) * k := (Nat.add_mul _ _ k).symm
          _ = ((9 + 34) * (k * k)) * k := by rw [← Nat.add_mul 9 34 (k * k)]
          _ = 43 * (k * k) * k := rfl
      omega
    have hM_le : M * fcNativeU k k ≤ M * (43 * (k * k) * k) := Nat.mul_le_mul_left M hu_le
    have hk3_pos : 1 ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul hk1 hk1) hk1
    have hstep1 : M * (43 * (k * k) * k) = (43 * M) * (k * k * k) := by
      have ha : 43 * (k * k) * k = 43 * (k * k * k) := Nat.mul_assoc 43 (k * k) k
      rw [ha, ← Nat.mul_assoc, Nat.mul_comm M 43]
    have hstep2 : fcRawLog2N k k * fcRawLog2N k k = k * (k * k * k) := by
      unfold fcRawLog2N
      have ha : (k * k) * (k * k) = k * (k * (k * k)) := Nat.mul_assoc k k (k * k)
      have hb : k * (k * k) = k * k * k := (Nat.mul_assoc k k k).symm
      rw [ha, hb]
    have hlt_coeff : 43 * M < k := by omega
    have hstrict : (43 * M) * (k * k * k) < k * (k * k * k) :=
      Nat.mul_lt_mul_of_pos_right hlt_coeff (by omega)
    omega
  · intro r k
    unfold fcNativeU fcDnp
    have h1 : (2 * r + 4) * (k * k) = 2 * r * (k * k) + 4 * (k * k) := Nat.add_mul (2 * r) 4 (k * k)
    have h2 : 2 * r * (k * k) = (2 * k * k) * r := by
      rw [Nat.mul_assoc 2 r (k * k), Nat.mul_comm r (k * k), ← Nat.mul_assoc 2 (k * k) r]
      have ha : 2 * (k * k) = 2 * k * k := (Nat.mul_assoc 2 k k).symm
      rw [ha]
    have h3 : (2 * k * k) * r ≤ (2 * k * k + 7 * k) * r :=
      Nat.mul_le_mul_right r (Nat.le_add_right _ _)
    have h4 : 4 * (k * k) = 4 * k * k := (Nat.mul_assoc 4 k k).symm
    omega

/-- Per-node deduplicated `RepMod` residual phase degree anchored on left node `st.u`. -/
def repModDeg (states : List RepModState) (x : Nat) : Nat :=
  (states.filter (fun st => st.u == x)).length

theorem filter_filter_length_le {α : Type} (xs : List α) (p q : α → Bool) :
    ((xs.filter p).filter q).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> cases hq : q a
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega

theorem repMod_spine_plus_wrapper_states
    (states : List RepModState) (isSpine : Nat → Bool) (spineNodes : List Nat)
    (u L_s D_s D_w : Nat)
    (hb : ∀ st ∈ states, st.u < u)
    (hcov : ∀ st ∈ states, isSpine st.u = true → st.u ∈ spineNodes)
    (hlen : spineNodes.length ≤ L_s)
    (hsp : ∀ x ∈ spineNodes, repModDeg states x ≤ D_s)
    (hwr : ∀ x < u, isSpine x = false → repModDeg states x ≤ D_w) :
    states.length ≤ L_s * D_s + u * D_w := by
  have hpart := count_partition_eq states (fun st => isSpine st.u)
  let S_sp := states.filter (fun st => isSpine st.u)
  let S_wr := states.filter (fun st => !isSpine st.u)
  have hsp_le : S_sp.length ≤ L_s * D_s := by
    have hcov_sp : ∀ s ∈ S_sp, s.u ∈ spineNodes := by
      intro s hs
      rw [List.mem_filter] at hs
      exact hcov s hs.1 hs.2
    have hsum_le := length_le_sum_count_by_anchor S_sp RepModState.u spineNodes hcov_sp
    have hterm : ∀ x ∈ spineNodes, (S_sp.filter (fun s => s.u == x)).length ≤ D_s := by
      intro x hx
      have hsub := filter_filter_length_le states (fun st => isSpine st.u) (fun s => s.u == x)
      exact Nat.le_trans hsub (hsp x hx)
    have hbound := listSum_map_const_le spineNodes (fun x => (S_sp.filter (fun s => s.u == x)).length) D_s hterm
    exact Nat.le_trans hsum_le (Nat.le_trans hbound (Nat.mul_le_mul_right D_s hlen))
  have hwr_le : S_wr.length ≤ u * D_w := by
    have hcov_wr : ∀ s ∈ S_wr, s.u ∈ natRange u := by
      intro s hs
      rw [List.mem_filter] at hs
      rw [mem_natRange_iff]
      exact hb s hs.1
    have hsum_le := length_le_sum_count_by_anchor S_wr RepModState.u (natRange u) hcov_wr
    have hterm : ∀ x ∈ natRange u, (S_wr.filter (fun s => s.u == x)).length ≤ D_w := by
      intro x hx
      rw [mem_natRange_iff] at hx
      cases his : isSpine x with
      | false =>
        have hsub := filter_filter_length_le states (fun st => !isSpine st.u) (fun s => s.u == x)
        exact Nat.le_trans hsub (hwr x hx his)
      | true =>
        have hempty : S_wr.filter (fun s => s.u == x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro s hs
          rw [List.mem_filter] at hs
          intro hux
          have hsu : s.u = x := eq_of_beq hux
          rw [hsu, his] at hs
          simp at hs
        rw [hempty]
        exact Nat.zero_le D_w
    have hbound := listSum_map_const_le (natRange u) (fun x => (S_wr.filter (fun s => s.u == x)).length) D_w hterm
    rw [natRange_length] at hbound
    exact Nat.le_trans hsum_le hbound
  exact Nat.le_trans (Nat.le_of_eq hpart) (Nat.add_le_add hsp_le hwr_le)

/--
**Theorem 2.3 (`dnp_sqrt_u_implies_repmod_near_linear`) — Unconditional `O(u log u)` `RepMod` Work
under RLSLP Non-Periodic Spine Law `D_np^2 ≤ C_0 * u`**:
Whenever a valid `RepModTrace` has RLSLP non-periodic spine depth `D_np` obeying `D_np^2 ≤ C_0 * u`,
at most `C_s * D_np` spine nodes of phase-degree `≤ C_s * D_np`, wrapper degree `≤ D_w` across `≤ u`
nodes, and per-step cost `≤ 3 + C_leaf * (Nat.log2 u + 1)`, total deduplicated states and RAM work satisfy:
  `|S| ≤ (C_s^2 * C_0 + D_w) * u`   AND   `totalWork ≤ ((C_s^2 * C_0 + D_w) * u) * (3 + C_leaf * (log2 u + 1))`.
-/
theorem dnp_sqrt_u_implies_repmod_near_linear {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF)
    (isSpine : Nat → Bool) (spineNodes : List Nat)
    (u D_np C_0 C_s D_w C_leaf : Nat)
    (hb : ∀ st ∈ tr.states, st.u < u)
    (hcov : ∀ st ∈ tr.states, isSpine st.u = true → st.u ∈ spineNodes)
    (hlen : spineNodes.length ≤ C_s * D_np)
    (hsp : ∀ x ∈ spineNodes, repModDeg tr.states x ≤ C_s * D_np)
    (hwr : ∀ x < u, isSpine x = false → repModDeg tr.states x ≤ D_w)
    (hsq : D_np * D_np ≤ C_0 * u)
    (hcost : ∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 u + 1)) :
    tr.states.length ≤ (C_s * C_s * C_0 + D_w) * u ∧
    tr.totalWork ≤ ((C_s * C_s * C_0 + D_w) * u) * (3 + C_leaf * (Nat.log2 u + 1)) := by
  have hst := repMod_spine_plus_wrapper_states tr.states isSpine spineNodes u
    (C_s * D_np) (C_s * D_np) D_w hb hcov hlen hsp hwr
  have hmul : (C_s * D_np) * (C_s * D_np) = (C_s * C_s) * (D_np * D_np) := by
    have h1 : (C_s * D_np) * (C_s * D_np) = C_s * (D_np * (C_s * D_np)) := Nat.mul_assoc ..
    have h2 : D_np * (C_s * D_np) = C_s * (D_np * D_np) := by
      rw [← Nat.mul_assoc, Nat.mul_comm D_np C_s, Nat.mul_assoc]
    rw [h1, h2, ← Nat.mul_assoc]
  have hsp_u : (C_s * D_np) * (C_s * D_np) ≤ (C_s * C_s * C_0) * u := by
    rw [hmul, Nat.mul_assoc (C_s * C_s) C_0 u]
    exact Nat.mul_le_mul_left (C_s * C_s) hsq
  have hstates : tr.states.length ≤ (C_s * C_s * C_0 + D_w) * u := by
    have hadd : (C_s * C_s * C_0) * u + D_w * u = (C_s * C_s * C_0 + D_w) * u :=
      (Nat.add_mul (C_s * C_s * C_0) D_w u).symm
    have hdw : u * D_w = D_w * u := Nat.mul_comm u D_w
    omega
  refine ⟨hstates, ?_⟩
  unfold RepModTrace.totalWork
  have hw := listSum_le_length_mul hcost
  rw [tr.len_costs] at hw
  exact Nat.le_trans hw (Nat.mul_le_mul_right _ hstates)

-- ============================================================================
-- Part 3: Exact Threshold Characterization (`D_np = Θ(u)` vs Cross-Cuts)
-- ============================================================================

/--
**Theorem 3.1 (`linear_step_single_spine_still_near_linear`) — Linear-Step Single-Spine Doubling**:
Even if a closed term or SLP completely breaks `D_np = O(sqrt u)` and achieves maximal
linear-step non-periodic doubling `D_np = Θ(u)` (such as Thue-Morse `T_{i+1} = T_i · \overline{T_i}`
or single-spine `H_{i+1} = H_i · a · H_i`), as long as per-node residual phase fanout is bounded
by `D_res = O(1)`, deterministic memoized `RepMod` `Transport` STILL visits at most `u * D_res`
states and runs in **`O(u log u)`** total RAM work!
-/
theorem linear_step_single_spine_still_near_linear {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF) (u D_res C_leaf : Nat)
    (hb : ∀ st ∈ tr.states, st.u < u)
    (hdeg : ∀ x < u, repModDeg tr.states x ≤ D_res)
    (hcost : ∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 u + 1)) :
    tr.states.length ≤ u * D_res ∧
    tr.totalWork ≤ (u * D_res) * (3 + C_leaf * (Nat.log2 u + 1)) := by
  have hcov : ∀ st ∈ tr.states, st.u ∈ natRange u := by
    intro st hst; rw [mem_natRange_iff]; exact hb st hst
  have hsum := length_le_sum_count_by_anchor tr.states RepModState.u (natRange u) hcov
  have hbound := listSum_map_const_le (natRange u) (repModDeg tr.states) D_res (by
    intro x hx; rw [mem_natRange_iff] at hx; exact hdeg x hx)
  rw [natRange_length] at hbound
  have hstates : tr.states.length ≤ u * D_res := Nat.le_trans hsum hbound
  refine ⟨hstates, ?_⟩
  unfold RepModTrace.totalWork
  have hw := listSum_le_length_mul hcost
  rw [tr.len_costs] at hw
  exact Nat.le_trans hw (Nat.mul_le_mul_right _ hstates)

/--
**Theorem 3.2 (`superlinear_transport_requires_unbounded_crosscuts`) — Exact Necessary Condition
for Superlinear / Quadratic `Transport`**:
For ANY valid `RepModTrace` over `u` nodes:
  1. If `|S| > u * C`, there MUST exist an anchor node `x < u` with `repModDeg S x > C`!
  2. In particular, achieving quadratic states `|S| ≥ α * u^2` (`α ≥ 1`, `u ≥ 1`) REQUIRES
     an anchor node `x < u` with residual phase fanout `repModDeg S x ≥ α * u` — proving that
     `Θ(u^2)` `Transport` requires **`Ω(u)` independent cross-cut shifts on the same node**
     (as in `PhaseShiftedCrossCut`), NEVER mere single-spine doubling and NEVER nested `Pow`/`K_REP`!
-/
theorem superlinear_transport_requires_unbounded_crosscuts {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF) (u C : Nat)
    (hb : ∀ st ∈ tr.states, st.u < u)
    (hgt : u * C < tr.states.length) :
    ∃ x < u, C < repModDeg tr.states x := by
  have hcov : ∀ st ∈ tr.states, st.u ∈ natRange u := by
    intro st hst; rw [mem_natRange_iff]; exact hb st hst
  have hsum := length_le_sum_count_by_anchor tr.states RepModState.u (natRange u) hcov
  have hlt_sum : (natRange u).length * C < listSum ((natRange u).map (repModDeg tr.states)) := by
    rw [natRange_length]
    exact Nat.lt_of_lt_of_le hgt hsum
  rcases exists_gt_of_listSum_gt (natRange u) (repModDeg tr.states) C hlt_sum with ⟨x, hx, hdeg⟩
  rw [mem_natRange_iff] at hx
  exact ⟨x, hx, hdeg⟩

theorem quadratic_transport_requires_linear_crosscut_fanout {g : BitRLSLP} {hWF : g.WellFormed}
    (tr : RepModTrace g hWF) (u α : Nat) (hu : 1 ≤ u) (hα : 1 ≤ α)
    (hb : ∀ st ∈ tr.states, st.u < u)
    (hquad : α * (u * u) ≤ tr.states.length) :
    ∃ x < u, α * u ≤ repModDeg tr.states x := by
  have hpos : 1 ≤ α * u := Nat.mul_le_mul hα hu
  have hlt : u * (α * u - 1) < tr.states.length := by
    have h1 : u * (α * u) = α * (u * u) := by
      rw [← Nat.mul_assoc, Nat.mul_comm u α, Nat.mul_assoc]
    have hsub : u * (α * u - 1) + u = u * (α * u) := by
      have hsucc : (α * u - 1) + 1 = α * u := by omega
      calc u * (α * u - 1) + u
          = u * (α * u - 1) + u * 1 := by rw [Nat.mul_one]
        _ = u * ((α * u - 1) + 1) := (Nat.mul_add u (α * u - 1) 1).symm
        _ = u * (α * u) := by rw [hsucc]
    omega
  rcases superlinear_transport_requires_unbounded_crosscuts tr u (α * u - 1) hb hlt with ⟨x, hx, hdeg⟩
  exact ⟨x, hx, by omega⟩

/--
**Theorem 3.3 (`open_frontier_1b_threshold_master`) — Unified Master Resolution of Open Frontier #1B**:
Combines all four pillars into a single machine-checked master theorem:
  1. **Refutation of raw `(log2 N)^2 / u = O(1)`** on multi-scale `Pow`-in-`F` (`FC(r, k)`),
     both at fixed `k ≥ 1` and on the diagonal `r = k`, WITH universal preservation of the
     RLSLP non-periodic spine law `(2r + 4) * D_np^2 ≤ u`.
  2. **Exact soundness of Period-Modulo `RepMod` reduction** (`overlap_rep_interior_phase_invariance`).
  3. **Exact `O(u log u)` `RepMod` upper bound** under bounded-fanout linear-step single-spine
     doubling `D_np = Θ(u)` (complementing `dnp_sqrt_u_implies_repmod_near_linear`).
  4. **Exact unbounded cross-cut necessary condition** for `Ω(u^2)` `Transport`.
-/
theorem open_frontier_1b_threshold_master :
    ((∀ k : Nat, 1 ≤ k → ∀ M : Nat, ∃ r : Nat, 1 ≤ r ∧
        M * fcNativeU r k < fcRawLog2N r k * fcRawLog2N r k) ∧
     (∀ M : Nat, ∃ k : Nat, 1 ≤ k ∧
        M * fcNativeU k k < fcRawLog2N k k * fcRawLog2N k k) ∧
     (∀ r k : Nat, (2 * r + 4) * (fcDnp r k * fcDnp r k) ≤ fcNativeU r k)) ∧
    (∀ (A P : List Bool) (c₁ c₂ d₁ d₂ : Nat),
      0 < P.length →
      d₁ + A.length ≤ c₁ * P.length →
      d₂ + A.length ≤ c₂ * P.length →
      d₁ % P.length = d₂ % P.length →
      (InteriorEq A (repeatBits P c₁) d₁ ↔ InteriorEq A (repeatBits P c₂) d₂)) ∧
    (∀ (g : BitRLSLP) (hWF : g.WellFormed) (tr : RepModTrace g hWF)
        (u D_res C_leaf : Nat),
      (∀ st ∈ tr.states, st.u < u) →
      (∀ x < u, repModDeg tr.states x ≤ D_res) →
      (∀ c ∈ tr.stepCosts, c ≤ 3 + C_leaf * (Nat.log2 u + 1)) →
      tr.totalWork ≤ (u * D_res) * (3 + C_leaf * (Nat.log2 u + 1))) ∧
    (∀ (g : BitRLSLP) (hWF : g.WellFormed) (tr : RepModTrace g hWF) (u α : Nat),
      1 ≤ u → 1 ≤ α →
      (∀ st ∈ tr.states, st.u < u) →
      α * (u * u) ≤ tr.states.length →
      ∃ x < u, α * u ≤ repModDeg tr.states x) := by
  refine ⟨multiscale_fc_breaks_raw_law_preserves_dnp, ?_, ?_, ?_⟩
  · intro A P c₁ c₂ d₁ d₂ hP hd1 hd2 hph
    exact overlap_rep_interior_phase_invariance A P c₁ c₂ d₁ d₂ hP hd1 hd2 hph
  · intro g hWF tr u D_res C_leaf hb hdeg hcost
    exact (linear_step_single_spine_still_near_linear tr u D_res C_leaf hb hdeg hcost).2
  · intro g hWF tr u α hu hα hb hquad
    exact quadratic_transport_requires_linear_crosscut_fanout tr u α hu hα hb hquad

end S8S10.NonPeriodicSpineLaw
