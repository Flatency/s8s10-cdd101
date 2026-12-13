/-
  Sprint 30 — Track 30E (`Candidate 101` / `s8s10-cdd101`)
  Keystone L1: Pure Closed-UTLC Routing-Tax & Copy-Tax Absorption Barrier
  vs Sequential-Arrival Lower Bounds

  Standalone Lean 4.24.0 Formalization (`Init`-only: zero `import`, zero Mathlib,
  zero `Std`, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings).

  Headline Theorems:
    1. `theorem_s8s10_degree3_arity`
       Every S8S10 10-tag interaction net node has total arity `<= 3` (`auxArity <= 2`).
    2. `theorem_deg3_net_near_handles_lt_pow2`
       Constructive BFS ball capacity on ANY degree-3 interaction net: at most
       `geoSum 2 d = 2^d - 1 < 2^d` distinguishable handles lie at distance `< d`.
    3. `theorem_degree3_routing_tax_absorption`
       Degree-3 Interaction Net Routing-Tax Theorem: routing `Q` independent queries
       to `N` distinguishable stored handles without global-address bypass forces
       `u >= (Q / 2) * d` native structural interactions whenever `2 * 2^d <= N`
       (and `u >= (Q / 2) * (D - 1)` whenever `2^D <= N`), formally absorbing ANY
       `O(Q * log2 N)` cell-probe lower bound into `O(u)`.
    4. `theorem_persistent_copy_tax_absorption`
       Persistent-Handle Backbone-Copy Absorption Theorem: any binary fan-out tree
       delivering `Q` independent observations of a `k`-bit state carried across a
       live spine of `V >= c * k` nodes (`1 <= c`) executes `Q - 1` spine duplications,
       forcing `c * k * Q <= u` and absorbing ANY `Omega(k * Q)` lower bound into `O(u)`.
    5. `theorem_closed_utlc_polarity_flip_bridge`
       Multi-Step Polarity-Flip Overhead & Scope-Depth Slot-Offset Conservation:
       proves exact zero-step impossibility for `.pos >< .pos`, exact `1`-step tightness
       and uniqueness of `dupPos >< app` (`APP` polarity inversion), strict `+1` slot
       increment of `lam >< dupNeg`, and exact scope-depth slot-offset separation
       (`s0 + d_w != s0 + d_u`) when two independent `.pos` handles meet via distinct
       nested lambda-binders (`d_w != d_u`).
    6. `theorem_utlc_superlinear_lb_necessary_conditions`
       Exact Necessary Condition for a Super-Linear `W1/W2-IO` Lower Bound on Closed UTLC:
       any closed-UTLC workload family achieving `T_RAM = omega(u)` MUST simultaneously
       violate BOTH routing-tax absorption AND copy-tax absorption AND generate
       super-linear query information per native structural step (`Q * I_q / u -> infty`).
    7. `theorem_keystone_l1_utlc_absorption_synthesis`
       Master Keystone L1 synthesis pairing all four barriers cleanly.
-/

namespace S8S10.UTLCRoutingAbsorptionBarrier

/-! ============================================================================
    PART 0 — Self-Contained `Init`-Only Arithmetic, `sumFin`, & Pigeonhole Toolkit
    ============================================================================ -/

/-- Exact finite sum `∑_{i : Fin n} f i` without Mathlib. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_mono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin_succ]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_mul_right (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.add_mul]

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.mul_add]

theorem exists_ge_of_sumFin_ge {n k : Nat} {f : Fin n → Nat} (hn : 0 < n)
    (hsum : n * k ≤ sumFin n f) : ∃ i : Fin n, k ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [sumFin_succ, sumFin_zero, Nat.zero_add, Nat.one_mul] at hsum
      exact hsum
    | succ m' =>
      rw [sumFin_succ (m' + 1), Nat.succ_mul (m' + 1)] at hsum
      by_cases hlast : k ≤ f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
      · exact ⟨⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩, hlast⟩
      · have hprev : (m' + 1) * k ≤ sumFin (m' + 1) (fun i => f i.castSucc) := by omega
        obtain ⟨j, hj⟩ := ih (by omega) hprev
        exact ⟨j.castSucc, hj⟩

/-- Geometric sum `∑_{i < d} b^i`. -/
def geoSum (b : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => geoSum b d + b ^ d

theorem geoSum_two_add_one (d : Nat) : geoSum 2 d + 1 = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [geoSum, Nat.pow_succ]
    omega

theorem geoSum_two_lt_pow (d : Nat) : geoSum 2 d < 2 ^ d := by
  have h := geoSum_two_add_one d
  omega

/-- Delete the first occurrence of `x` from a `List Nat`. -/
def eraseOne (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => if a == x then as else a :: eraseOne x as

theorem eraseOne_length_add_one {x : Nat} {L : List Nat} (hx : x ∈ L) :
    (eraseOne x L).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp [eraseOne]
    · have hbeq : (a == x) = false := by
        cases h : (a == x)
        · rfl
        · exact absurd (eq_of_beq h) hax
      have hx' : x ∈ as := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ htail => exact htail
      simp only [eraseOne, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hx'
      omega

theorem mem_eraseOne_of_ne {x y : Nat} {L : List Nat} (hne : y ≠ x) (hy : y ∈ L) :
    y ∈ eraseOne x L := by
  induction L with
  | nil => cases hy
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp only [eraseOne, beq_self_eq_true, ↓reduceIte]
      cases hy with
      | head => exact absurd rfl hne
      | tail _ htail => exact htail
    · have hbeq : (a == x) = false := by
        cases h : (a == x)
        · rfl
        · exact absurd (eq_of_beq h) hax
      simp only [eraseOne, hbeq]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (ih htail)

/-- Constructive injective-into-list pigeonhole: an injective `h : Fin N → Nat`
    can hit at most `L.length` elements of any list `L`. -/
theorem count_mem_list_le_length : ∀ {N : Nat} (h : Fin N → Nat) (L : List Nat),
    (∀ i j : Fin N, h i = h j → i = j) →
    sumFin N (fun i => if h i ∈ L then 1 else 0) ≤ L.length := by
  intro N
  induction N with
  | zero =>
    intro _ L _
    simp [sumFin]
  | succ n ih =>
    intro h L hinj
    simp only [sumFin_succ]
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hinj' : ∀ i j : Fin n, h i.castSucc = h j.castSucc → i = j := by
      intro i j heq
      have hcast := hinj i.castSucc j.castSucc heq
      exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hcast)
    by_cases hmem : h last ∈ L
    · have hsub :
          sumFin n (fun i => if h i.castSucc ∈ L then 1 else 0) ≤
          sumFin n (fun i => if h i.castSucc ∈ eraseOne (h last) L then 1 else 0) := by
        apply sumFin_mono
        intro i
        by_cases hi : h i.castSucc ∈ L
        · have hne : h i.castSucc ≠ h last := by
            intro heq
            have hidx := hinj i.castSucc last heq
            have hval : i.val = n := by simpa [last, Fin.castSucc] using congrArg Fin.val hidx
            omega
          have hi' : h i.castSucc ∈ eraseOne (h last) L := mem_eraseOne_of_ne hne hi
          rw [if_pos hi, if_pos hi']
          exact Nat.le_refl 1
        · rw [if_neg hi]
          exact Nat.zero_le _
      have hrec := ih (fun i => h i.castSucc) (eraseOne (h last) L) hinj'
      have hle : sumFin n (fun i => if h i.castSucc ∈ L then 1 else 0) ≤ (eraseOne (h last) L).length :=
        Nat.le_trans hsub hrec
      have hlen := eraseOne_length_add_one hmem
      rw [if_pos hmem]
      omega
    · have hrec := ih (fun i => h i.castSucc) L hinj'
      rw [if_neg hmem, Nat.add_zero]
      exact hrec

/-- Recursive list flat-map with explicit length bound (zero Mathlib). -/
def mapAppend (f : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | a :: as => f a ++ mapAppend f as

theorem length_mapAppend_le (f : Nat → List Nat) (B : Nat) (hB : ∀ v, (f v).length ≤ B) :
    ∀ xs : List Nat, (mapAppend f xs).length ≤ B * xs.length
  | [] => by simp [mapAppend]
  | a :: as => by
    simp only [mapAppend, List.length_append, List.length_cons, Nat.mul_succ]
    have h1 := hB a
    have h2 := length_mapAppend_le f B hB as
    omega

theorem mem_mapAppend_of_mem {f : Nat → List Nat} {u v : Nat} :
    ∀ {xs : List Nat}, u ∈ xs → v ∈ f u → v ∈ mapAppend f xs := by
  intro xs hu hv
  induction xs with
  | nil => cases hu
  | cons a as ih =>
    simp only [mapAppend, List.mem_append]
    cases hu with
    | head => exact Or.inl hv
    | tail _ htail => exact Or.inr (ih htail)

/-! ============================================================================
    PART 1 — Exact 10-Tag S8S10 Degree-3 Arity & Routing-Tax Absorption Theorem
    ============================================================================ -/

/-- Exact polarized port polarity in S8S10 (`Candidate 101`). -/
inductive Polarity where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- Exact 10-tag S8S10 polarized interaction net alphabet (`LS10FusedNet`). -/
inductive S8S10Tag where
  | lam
  | app
  | lapp
  | frc
  | nfrcPos
  | nfrcNeg
  | dupPos
  | dupNeg
  | eraPos
  | eraNeg
  deriving Repr, DecidableEq

/-- Principal port polarity for each S8S10 node tag (matching `TAG_PRINCIPAL`). -/
def principalPol : S8S10Tag → Polarity
  | .lam     => .pos
  | .lapp    => .pos
  | .nfrcPos => .pos
  | .eraPos  => .pos
  | .dupPos  => .pos
  | .app     => .neg
  | .frc     => .neg
  | .nfrcNeg => .neg
  | .eraNeg  => .neg
  | .dupNeg  => .neg

/-- Auxiliary port polarities for each S8S10 node tag (matching `TAG_AUX`). -/
def auxPols : S8S10Tag → List Polarity
  | .lam     => [.pos, .neg]
  | .app     => [.neg, .pos]
  | .lapp    => [.neg, .neg]
  | .frc     => [.pos]
  | .nfrcNeg => [.pos]
  | .nfrcPos => [.neg]
  | .eraNeg  => []
  | .eraPos  => []
  | .dupNeg  => [.pos, .pos]
  | .dupPos  => [.neg, .neg]

/-- Number of auxiliary ports on an S8S10 node. -/
def auxArity (t : S8S10Tag) : Nat := (auxPols t).length

/-- Total arity (`1` principal port + auxiliary ports) on an S8S10 node. -/
def totalArity (t : S8S10Tag) : Nat := 1 + auxArity t

/-- **Theorem 1.1 (`theorem_s8s10_degree3_arity`)**:
    Every node tag in the exact 10-tag S8S10 calculus has total arity `≤ 3`
    (`1` principal port + at most `2` auxiliary ports). -/
theorem theorem_s8s10_degree3_arity (t : S8S10Tag) :
    totalArity t ≤ 3 ∧ auxArity t ≤ 2 := by
  cases t <;> decide

/-- Abstract degree-3 S8S10 interaction net routing graph: every node `v` carries
    an S8S10 tag and fans out along at most `auxArity (tag v) ≤ 2` outgoing links. -/
structure Deg3Net where
  tag : Nat → S8S10Tag
  auxAdj : Nat → List Nat
  hAuxBound : ∀ v : Nat, (auxAdj v).length ≤ auxArity (tag v)

theorem deg3Net_outdegree_le_two (G : Deg3Net) (v : Nat) :
    (G.auxAdj v).length ≤ 2 :=
  Nat.le_trans (G.hAuxBound v) (theorem_s8s10_degree3_arity (G.tag v)).2

/-- Exact `k`-hop BFS frontier starting from `root` in a `Deg3Net`. -/
def bfsLayer (G : Deg3Net) (root : Nat) : Nat → List Nat
  | 0 => [root]
  | k + 1 => mapAppend G.auxAdj (bfsLayer G root k)

/-- All nodes reachable in strictly fewer than `d` hops (`0, 1, ..., d - 1`). -/
def bfsBall (G : Deg3Net) (root : Nat) : Nat → List Nat
  | 0 => []
  | d + 1 => bfsBall G root d ++ bfsLayer G root d

theorem bfsLayer_length_le_pow2 (G : Deg3Net) (root : Nat) :
    ∀ k : Nat, (bfsLayer G root k).length ≤ 2 ^ k
  | 0 => by simp [bfsLayer]
  | k + 1 => by
    simp only [bfsLayer]
    have h1 := length_mapAppend_le G.auxAdj 2 (deg3Net_outdegree_le_two G) (bfsLayer G root k)
    have h2 := bfsLayer_length_le_pow2 G root k
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 h2)

theorem bfsBall_length_le_geoSum (G : Deg3Net) (root : Nat) :
    ∀ d : Nat, (bfsBall G root d).length ≤ geoSum 2 d
  | 0 => by simp [bfsBall, geoSum]
  | d + 1 => by
    simp only [bfsBall, List.length_append, geoSum]
    have h1 := bfsBall_length_le_geoSum G root d
    have h2 := bfsLayer_length_le_pow2 G root d
    omega

/-- Directed path of exact length `k` from `root` to `v` inside `G`. -/
inductive NetPath (G : Deg3Net) (root : Nat) : Nat → Nat → Prop where
  | nil : NetPath G root 0 root
  | step {k u v : Nat} : NetPath G root k u → v ∈ G.auxAdj u → NetPath G root (k + 1) v

theorem mem_bfsLayer_of_netPath {G : Deg3Net} {root k v : Nat}
    (hp : NetPath G root k v) : v ∈ bfsLayer G root k := by
  induction hp with
  | nil => exact List.Mem.head _
  | step _ huv ih => exact mem_mapAppend_of_mem ih huv

theorem mem_bfsBall_of_lt {G : Deg3Net} {root k d v : Nat}
    (hk : k < d) (hm : v ∈ bfsLayer G root k) : v ∈ bfsBall G root d := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [bfsBall, List.mem_append]
    by_cases heq : k = d
    · subst heq; exact Or.inr hm
    · exact Or.inl (ih (by omega))

/-- **Theorem 1.2 (`theorem_deg3_net_near_handles_lt_pow2`)**:
    In ANY degree-3 S8S10 interaction net `G` storing `N` distinguishable handles
    (`handle : Fin N → Nat` injective), if every handle `i` with routing distance
    `dist i < d` is reachable from `root` by a valid net path of length `dist i`,
    then strictly fewer than `2^d` handles (`≤ geoSum 2 d`) sit at distance `< d`. -/
theorem theorem_deg3_net_near_handles_lt_pow2
    (G : Deg3Net) (root N d : Nat)
    (handle : Fin N → Nat)
    (dist : Fin N → Nat)
    (hInj : ∀ i j : Fin N, handle i = handle j → i = j)
    (hReach : ∀ i : Fin N, NetPath G root (dist i) (handle i)) :
    sumFin N (fun i => if dist i < d then 1 else 0) ≤ geoSum 2 d ∧
    sumFin N (fun i => if dist i < d then 1 else 0) < 2 ^ d := by
  have hSub :
      sumFin N (fun i => if dist i < d then 1 else 0) ≤
      sumFin N (fun i => if handle i ∈ bfsBall G root d then 1 else 0) := by
    apply sumFin_mono
    intro i
    by_cases hlt : dist i < d
    · have hm : handle i ∈ bfsBall G root d :=
        mem_bfsBall_of_lt hlt (mem_bfsLayer_of_netPath (hReach i))
      simp [hlt, hm]
    · simp [hlt]
  have hPig := count_mem_list_le_length handle (bfsBall G root d) hInj
  have hBall := bfsBall_length_le_geoSum G root d
  have hGeo := Nat.le_trans (Nat.le_trans hSub hPig) hBall
  exact ⟨hGeo, Nat.lt_of_le_of_lt hGeo (geoSum_two_lt_pow d)⟩

/-- **HEADLINE THEOREM 1 (`theorem_degree3_routing_tax_absorption`)**:
    **Degree-3 Interaction Net Routing-Tax Absorption Theorem.**
    For ANY degree-3 S8S10 interaction net `G` routing `Q` independent queries to
    `N` distinguishable stored handles (`handle : Fin N → Nat` injective) without
    global-address bypass:
    1. **Far-Handle Density & Uniform-Sweep Cost:** Whenever `2 * 2^d ≤ N` (i.e., `2^d ≤ N / 2`),
       at least `N / 2` stored handles lie at graph distance `≥ d` from `root`, forcing
       the exact aggregate distance across all `N` handles to satisfy `(N / 2) * d ≤ ∑_i dist i`,
       and guaranteeing an adversarial/far target `i*` with `dist i* ≥ d`.
    2. **Multi-Query Routing Lower Bound (`Ω(Q · log₂ N)`):** For ANY `Q`-query workload
       whose queries hit the far half (`dist (target q) ≥ d`) at least `Q / 2` times
       (which holds both for uniform cycles over all `N` handles and for average/adversarial
       queries) and whose native structural step count `u` accounts for routing
       (`∑_{q : Fin Q} dist (target q) ≤ u`), the net itself MUST execute:
         `(Q / 2) * d ≤ u`!
    3. **Formal Absorption of `O(Q · log₂ N)` Cell-Probe Lower Bounds:** For ANY `Q ≥ 2`
       and ANY cell-probe lower bound `T_LB ≤ c * (Q * d)`,
         `T_LB ≤ 3 * c * u` (`O(u)`),
       unconditionally absorbing any `O(Q · log₂ N)` lower bound into `O(u)`! -/
theorem theorem_degree3_routing_tax_absorption
    (G : Deg3Net) (root N d Q c u T_LB : Nat)
    (handle : Fin N → Nat)
    (dist : Fin N → Nat)
    (target : Fin Q → Fin N)
    (hInj : ∀ i j : Fin N, handle i = handle j → i = j)
    (hReach : ∀ i : Fin N, NetPath G root (dist i) (handle i))
    (hN : 2 * 2 ^ d ≤ N)
    (hQ : 2 ≤ Q)
    (hFarQueries : Q / 2 ≤ sumFin Q (fun q => if dist (target q) < d then 0 else 1))
    (hRouteCost : sumFin Q (fun q => dist (target q)) ≤ u)
    (hTLB : T_LB ≤ c * (Q * d)) :
    (N / 2 ≤ sumFin N (fun i => if dist i < d then 0 else 1)) ∧
    ((N / 2) * d ≤ sumFin N dist) ∧
    ((Q / 2) * d ≤ u) ∧
    (T_LB ≤ 3 * c * u) := by
  -- 1. Near handles < 2^d <= N / 2, hence >= N / 2 far handles.
  have hNear := (theorem_deg3_net_near_handles_lt_pow2 G root N d handle dist hInj hReach).2
  have hSplitN :
      sumFin N (fun i => if dist i < d then 1 else 0) +
      sumFin N (fun i => if dist i < d then 0 else 1) = N := by
    rw [← sumFin_add]
    have h1 : ∀ i : Fin N, (if dist i < d then 1 else 0) + (if dist i < d then 0 else 1) = 1 := by
      intro i; by_cases h : dist i < d <;> simp [h]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  have hFarN : N / 2 ≤ sumFin N (fun i => if dist i < d then 0 else 1) := by omega
  have hSumN : (N / 2) * d ≤ sumFin N dist := by
    have hpt : ∀ i : Fin N, (if dist i < d then 0 else 1) * d ≤ dist i := by
      intro i; by_cases h : dist i < d
      · simp [h]
      · simp only [h, ↓reduceIte, Nat.one_mul]; omega
    calc (N / 2) * d
        ≤ sumFin N (fun i => if dist i < d then 0 else 1) * d := Nat.mul_le_mul_right d hFarN
      _ = sumFin N (fun i => (if dist i < d then 0 else 1) * d) := (sumFin_mul_right N d _).symm
      _ ≤ sumFin N dist := sumFin_mono hpt
  -- 2. Q-query routing lower bound: (Q / 2) * d <= u.
  have hRouteQ : (Q / 2) * d ≤ u := by
    have hptQ : ∀ q : Fin Q, (if dist (target q) < d then 0 else 1) * d ≤ dist (target q) := by
      intro q; by_cases h : dist (target q) < d
      · simp [h]
      · simp only [h, ↓reduceIte, Nat.one_mul]; omega
    calc (Q / 2) * d
        ≤ sumFin Q (fun q => if dist (target q) < d then 0 else 1) * d :=
          Nat.mul_le_mul_right d hFarQueries
      _ = sumFin Q (fun q => (if dist (target q) < d then 0 else 1) * d) :=
          (sumFin_mul_right Q d _).symm
      _ ≤ sumFin Q (fun q => dist (target q)) := sumFin_mono hptQ
      _ ≤ u := hRouteCost
  -- 3. Formal absorption: Q <= 3 * (Q / 2) for Q >= 2, so T_LB <= 3 * c * u.
  have hQ3 : Q ≤ 3 * (Q / 2) := by omega
  have hQd : Q * d ≤ 3 * ((Q / 2) * d) := by
    calc Q * d
        ≤ (3 * (Q / 2)) * d := Nat.mul_le_mul_right d hQ3
      _ = 3 * ((Q / 2) * d) := Nat.mul_assoc 3 (Q / 2) d
  have hAbsorb : T_LB ≤ 3 * c * u := by
    calc T_LB
        ≤ c * (Q * d) := hTLB
      _ ≤ c * (3 * ((Q / 2) * d)) := Nat.mul_le_mul_left c hQd
      _ ≤ c * (3 * u) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left 3 hRouteQ)
      _ = 3 * c * u := by rw [← Nat.mul_assoc, Nat.mul_comm c 3]
  exact ⟨hFarN, hSumN, hRouteQ, hAbsorb⟩

/-- **Corollary 1.3 (`theorem_degree3_routing_tax_from_pow2`)**:
    Direct formulation from `N ≥ 2^D` (`D ≥ 2`): setting `d = D - 1` gives `2 * 2^d ≤ N`,
    forcing `(Q / 2) * (D - 1) ≤ u` and absorbing ANY `T_LB ≤ c * (Q * D)` into `6 * c * u`! -/
theorem theorem_degree3_routing_tax_from_pow2
    (G : Deg3Net) (root N D Q c u T_LB : Nat)
    (handle : Fin N → Nat)
    (dist : Fin N → Nat)
    (target : Fin Q → Fin N)
    (hInj : ∀ i j : Fin N, handle i = handle j → i = j)
    (hReach : ∀ i : Fin N, NetPath G root (dist i) (handle i))
    (hD : 2 ≤ D)
    (hN : 2 ^ D ≤ N)
    (hQ : 2 ≤ Q)
    (hFarQueries : Q / 2 ≤ sumFin Q (fun q => if dist (target q) < D - 1 then 0 else 1))
    (hRouteCost : sumFin Q (fun q => dist (target q)) ≤ u)
    (hTLB : T_LB ≤ c * (Q * D)) :
    ((Q / 2) * (D - 1) ≤ u) ∧ (T_LB ≤ 6 * c * u) := by
  have hN2 : 2 * 2 ^ (D - 1) ≤ N := by
    have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
      cases D with
      | zero => omega
      | succ d' =>
        simp only [Nat.succ_sub_one, Nat.pow_succ]
        rw [Nat.mul_comm]
    omega
  have hMain := theorem_degree3_routing_tax_absorption G root N (D - 1) Q (2 * c) u T_LB
    handle dist target hInj hReach hN2 hQ hFarQueries hRouteCost (by
      have hD2 : D ≤ 2 * (D - 1) := by omega
      calc T_LB
          ≤ c * (Q * D) := hTLB
        _ ≤ c * (Q * (2 * (D - 1))) :=
            Nat.mul_le_mul_left c (Nat.mul_le_mul_left Q hD2)
        _ = (2 * c) * (Q * (D - 1)) := by
            rw [Nat.mul_comm Q (2 * (D - 1)), ← Nat.mul_assoc, ← Nat.mul_assoc,
                Nat.mul_comm c 2, Nat.mul_assoc (2 * c) (D - 1) Q, Nat.mul_comm (D - 1) Q])
  have h6 : 3 * (2 * c) * u = 6 * c * u := by
    rw [← Nat.mul_assoc 3 2 c]
  exact ⟨hMain.2.2.1, by simpa [h6] using hMain.2.2.2⟩

theorem exists_ge_of_far_count_pos : ∀ (N d : Nat) (dist : Fin N → Nat),
    1 ≤ sumFin N (fun i => if dist i < d then 0 else 1) →
    ∃ i : Fin N, d ≤ dist i
  | 0, _, _, h => by simp [sumFin] at h
  | m + 1, d, dist, h => by
    by_cases hlast : d ≤ dist ⟨m, Nat.lt_succ_self m⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · have hlt : dist ⟨m, Nat.lt_succ_self m⟩ < d := by omega
      rw [sumFin_succ] at h
      simp only [hlt, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨j, hj⟩ := exists_ge_of_far_count_pos m d (fun i => dist i.castSucc) h
      exact ⟨j.castSucc, hj⟩

/-- **Corollary 1.4 (`theorem_deg3_uniform_existential_far_query`)**:
    In ANY `Deg3Net` with `2 * 2^d ≤ N` (`N ≥ 2`), there unconditionally EXISTS a
    `Q`-query sequence (`target : Fin Q → Fin N`) hitting a far handle on EVERY query,
    achieving `Q * d ≤ ∑ dist (target q)` (hence `(Q / 2) * d ≤ u`)! -/
theorem theorem_deg3_uniform_existential_far_query
    (G : Deg3Net) (root N d Q : Nat)
    (handle : Fin N → Nat)
    (dist : Fin N → Nat)
    (hInj : ∀ i j : Fin N, handle i = handle j → i = j)
    (hReach : ∀ i : Fin N, NetPath G root (dist i) (handle i))
    (hN : 2 * 2 ^ d ≤ N) :
    ∃ target : Fin Q → Fin N,
      (Q / 2 ≤ sumFin Q (fun q => if dist (target q) < d then 0 else 1)) ∧
      (Q * d ≤ sumFin Q (fun q => dist (target q))) := by
  have hPowPos : 1 ≤ 2 ^ d := by
    induction d with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hNear := (theorem_deg3_net_near_handles_lt_pow2 G root N d handle dist hInj hReach).2
  have hSplitN :
      sumFin N (fun i => if dist i < d then 1 else 0) +
      sumFin N (fun i => if dist i < d then 0 else 1) = N := by
    rw [← sumFin_add]
    have h1 : ∀ i : Fin N, (if dist i < d then 1 else 0) + (if dist i < d then 0 else 1) = 1 := by
      intro i; by_cases h : dist i < d <;> simp [h]
    rw [sumFin_congr h1, sumFin_const, Nat.mul_one]
  have hFarPos : 1 ≤ sumFin N (fun i => if dist i < d then 0 else 1) := by omega
  obtain ⟨iFar, hiFar⟩ := exists_ge_of_far_count_pos N d dist hFarPos
  refine ⟨fun _ => iFar, ?_, ?_⟩
  · have hnotlt : ¬ (dist iFar < d) := by omega
    have hcon : ∀ q : Fin Q, (if dist iFar < d then 0 else 1) = 1 := by
      intro _; simp [hnotlt]
    rw [sumFin_congr hcon, sumFin_const, Nat.mul_one]
    exact Nat.div_le_self Q 2
  · calc Q * d
        = sumFin Q (fun _ => d) := (sumFin_const Q d).symm
      _ ≤ sumFin Q (fun _ => dist iFar) := sumFin_mono (fun _ => hiFar)

/-! ============================================================================
    PART 2 — Persistent-Handle Backbone-Copy Absorption Theorem
    ============================================================================ -/

/-- Binary `dup` fan-out tree routing a single persistent handle to `Q` independent
    query sites (`leaf` = 1 query site, `fork l r` = 1 `dup` split). -/
inductive DupTree where
  | leaf
  | fork (l r : DupTree)
  deriving Repr, DecidableEq

/-- Number of query leaves fed by a `DupTree`. -/
def DupTree.leaves : DupTree → Nat
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

/-- Number of internal `dup` fork nodes in a `DupTree`. -/
def DupTree.forks : DupTree → Nat
  | .leaf => 0
  | .fork l r => 1 + l.forks + r.forks

/-- Every binary fan-out tree feeding `Q` independent queries has exact `Q - 1`
    internal `dup` forks (`0` axioms!). -/
theorem dupTree_forks_add_one (t : DupTree) : t.forks + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp only [DupTree.forks, DupTree.leaves]
    omega

/-- **HEADLINE THEOREM 2 (`theorem_persistent_copy_tax_absorption`)**:
    **Persistent-Handle Backbone-Copy Absorption Theorem.**
    Whenever `Q ≥ 1` queries independently observe a `k`-bit state carried across a
    persistent live spine of `V ≥ c * k` net nodes (`1 ≤ c`) via ANY binary `dup`
    fan-out tree `T` (`T.leaves = Q`), where:
      - constructing the `V`-node spine costs `u_write ≥ V`,
      - each of the `T.forks = Q - 1` spine duplications costs `≥ V` native `dup` steps
        (`T.forks * V ≤ u_copy`),
      - `u_write + u_copy ≤ u`,
    the net MUST execute at least **`c * k * Q ≤ u`** native interactions,
    formally absorbing ANY `Ω(k · Q)` query lower bound `T_LB ≤ α * (k * Q)` into
    **`T_LB ≤ α * u`** (`O(u)`)! -/
theorem theorem_persistent_copy_tax_absorption
    (T : DupTree) (k Q V c α u_write u_copy u T_LB : Nat)
    (hc : 1 ≤ c)
    (hQ : T.leaves = Q)
    (hSpine : c * k ≤ V)
    (hWrite : V ≤ u_write)
    (hCopy : T.forks * V ≤ u_copy)
    (hTotal : u_write + u_copy ≤ u)
    (hTLB : T_LB ≤ α * (k * Q)) :
    (c * k * Q ≤ u) ∧ (k * Q ≤ u) ∧ (T_LB ≤ α * u) := by
  have hTree : T.forks + 1 = Q := by rw [← hQ]; exact dupTree_forks_add_one T
  have hVQ : Q * V ≤ u := by
    calc Q * V
        = (T.forks + 1) * V := by rw [hTree]
      _ = T.forks * V + 1 * V := Nat.add_mul T.forks 1 V
      _ = T.forks * V + V := by rw [Nat.one_mul]
      _ ≤ u_copy + u_write := by omega
      _ ≤ u := by omega
  have hckQ : c * k * Q ≤ u := by
    calc c * k * Q
        = Q * (c * k) := Nat.mul_comm (c * k) Q
      _ ≤ Q * V := Nat.mul_le_mul_left Q hSpine
      _ ≤ u := hVQ
  have hkQ : k * Q ≤ u := by
    have h1 : 1 * (k * Q) ≤ c * (k * Q) := Nat.mul_le_mul_right (k * Q) hc
    rw [Nat.one_mul, ← Nat.mul_assoc] at h1
    exact Nat.le_trans h1 hckQ
  have hAbsorb : T_LB ≤ α * u := Nat.le_trans hTLB (Nat.mul_le_mul_left α hkQ)
  exact ⟨hckQ, hkQ, hAbsorb⟩

/-- **Corollary 2.1 (`theorem_binsel1_copy_tax_absorption`)**:
    Exact instantiation for `BIN_SEL_1(k, x)` (`V = 4k + 13`, `u_write = 32k + 25`,
    empirical `Δu = 12k + 59 ≥ V` per extra query): `4 * k * Q ≤ u` and any
    `α * k * Q` lower bound collapses to `α * u`. -/
theorem theorem_binsel1_copy_tax_absorption
    (T : DupTree) (k Q α u : Nat)
    (hQ : T.leaves = Q)
    (hTotal : (32 * k + 25) + T.forks * (4 * k + 13) ≤ u) :
    (4 * k * Q ≤ u) ∧ (α * (k * Q) ≤ α * u) := by
  have hMain := theorem_persistent_copy_tax_absorption T k Q (4 * k + 13) 4 α
    (32 * k + 25) (T.forks * (4 * k + 13)) u (α * (k * Q))
    (by decide) hQ (by omega) (by omega) (Nat.le_refl _) hTotal (Nat.le_refl _)
  exact ⟨hMain.1, hMain.2.2⟩

/-! ============================================================================
    PART 3 — Multi-Step Polarity-Flip Overhead & Scope-Depth Slot-Offset Barrier
    ============================================================================ -/

/-- Active-pair polarity predicate in polarized S8S10: principal ports MUST have
    opposite polarities (`.pos >< .neg` or `.neg >< .pos`). -/
def canFormActivePair (p₁ p₂ : Polarity) : Bool :=
  p₁ != p₂

/-- State of a polarized `dup` fan token (`dupPos` or `dupNeg`) at dyadic `slot`. -/
structure FanState where
  pol : Polarity
  slot : Nat
  deriving Repr, DecidableEq

/-- Complete enumeration of S8S10 structural interaction rules acting on a `dup` fan
    (`LS10FusedNet` exact polarized semantics, lines 2360-2580). -/
inductive FanRule where
  | dupApp_arg   -- `dupPos >< app` → `app.1` (arg): flips `.pos → .neg`, preserves `slot`
  | dupApp_res   -- `dupPos >< app` → `app.2` (res): keeps `.pos → .pos`, preserves `slot`
  | dupLam_bind  -- `lam >< dupNeg` → `lam.1` (bind): flips `.neg → .pos`, shifts `slot + 1`
  | dupLam_body  -- `lam >< dupNeg` → `lam.2` (body): keeps `.neg → .neg`, shifts `slot + 1`
  | dupLapp      -- `lapp >< dupNeg` → `lapp.1/2`: keeps `.neg → .neg`, preserves `slot`
  | dupDemand    -- `dupPos >< frc/nfrcNeg` or `nfrcPos >< dupNeg`: preserves `pol` & `slot`
  | dupComm      -- `dupPos >< dupNeg` commutation: preserves `pol` & `slot`
  deriving Repr, DecidableEq

/-- Exact single-step polarized fan transition function in S8S10. -/
def applyFanRule : FanRule → FanState → Option FanState
  | .dupApp_arg,  ⟨.pos, s⟩ => some ⟨.neg, s⟩
  | .dupApp_res,  ⟨.pos, s⟩ => some ⟨.pos, s⟩
  | .dupLam_bind, ⟨.neg, s⟩ => some ⟨.pos, s + 1⟩
  | .dupLam_body, ⟨.neg, s⟩ => some ⟨.neg, s + 1⟩
  | .dupLapp,     ⟨.neg, s⟩ => some ⟨.neg, s⟩
  | .dupDemand,   ⟨p, s⟩    => some ⟨p, s⟩
  | .dupComm,     ⟨p, s⟩    => some ⟨p, s⟩
  | _,            _         => none

/-- Multi-step polarized fan transition trace. -/
inductive FanTrace : List FanRule → FanState → FanState → Prop where
  | nil (st : FanState) : FanTrace [] st st
  | cons {r : FanRule} {rs : List FanRule} {st₀ st₁ st₂ : FanState} :
      applyFanRule r st₀ = some st₁ →
      FanTrace rs st₁ st₂ →
      FanTrace (r :: rs) st₀ st₂

/-- Every `.pos → .neg` fan trace has length `≥ 1` AND MUST use `FanRule.dupApp_arg`
    (the UNIQUE S8S10 rule inverting `.pos → .neg`). -/
theorem fanTrace_pos_to_neg_requires_dupApp_arg :
    ∀ {rs : List FanRule} {s s' : Nat},
    FanTrace rs ⟨.pos, s⟩ ⟨.neg, s'⟩ →
    1 ≤ rs.length ∧ FanRule.dupApp_arg ∈ rs := by
  intro rs
  induction rs with
  | nil =>
    intro s s' h
    cases h
  | cons r rs ih =>
    intro s s' h
    cases h with
    | cons hstep hrest =>
      cases r with
      | dupApp_arg =>
        exact ⟨by simp, List.Mem.head _⟩
      | dupApp_res =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem⟩
      | dupLam_bind => simp [applyFanRule] at hstep
      | dupLam_body => simp [applyFanRule] at hstep
      | dupLapp => simp [applyFanRule] at hstep
      | dupDemand =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem⟩
      | dupComm =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem⟩

/-- Slot never decreases along any S8S10 `FanTrace`. -/
theorem fanTrace_slot_mono : ∀ {ts : List FanRule} {a b : FanState},
    FanTrace ts a b → a.slot ≤ b.slot
  | [], _, _, .nil _ => Nat.le_refl _
  | r0 :: ts0, a, b, .cons (st₁ := st₁) hs hr => by
    have hstepLe : a.slot ≤ st₁.slot := by
      cases r0 <;> cases a with
      | mk pa sa =>
        cases pa <;> simp [applyFanRule] at hs <;> subst hs <;> dsimp <;> omega
    exact Nat.le_trans hstepLe (fanTrace_slot_mono hr)

/-- Every `.neg → .pos` fan trace has length `≥ 1`, MUST use `FanRule.dupLam_bind`
    (the UNIQUE S8S10 rule inverting `.neg → .pos`), and strictly increments `slot`. -/
theorem fanTrace_neg_to_pos_requires_dupLam_bind :
    ∀ {rs : List FanRule} {s s' : Nat},
    FanTrace rs ⟨.neg, s⟩ ⟨.pos, s'⟩ →
    1 ≤ rs.length ∧ FanRule.dupLam_bind ∈ rs ∧ s < s' := by
  intro rs
  induction rs with
  | nil =>
    intro s s' h
    cases h
  | cons r rs ih =>
    intro s s' h
    cases h with
    | cons hstep hrest =>
      cases r with
      | dupLam_bind =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have hle := fanTrace_slot_mono hrest
        dsimp at hle
        exact ⟨by simp, List.Mem.head _, by omega⟩
      | dupLam_body =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem, hlt⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem, by omega⟩
      | dupLapp =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem, hlt⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem, hlt⟩
      | dupDemand =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem, hlt⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem, hlt⟩
      | dupComm =>
        simp only [applyFanRule, Option.some.injEq] at hstep
        subst hstep
        have ⟨_, hmem, hlt⟩ := ih hrest
        exact ⟨by simp, List.Mem.tail _ hmem, hlt⟩
      | dupApp_arg => simp [applyFanRule] at hstep
      | dupApp_res => simp [applyFanRule] at hstep

/-- **HEADLINE THEOREM 3 (`theorem_closed_utlc_polarity_flip_bridge`)**:
    **Multi-Step Polarity-Flip Overhead & Scope-Depth Slot-Offset Conservation.**
    Characterizes the EXACT minimum structural interaction steps needed for a closed
    UTLC context to bring two independently synthesized `.pos` fan histories into a
    single `dupPos >< dupNeg` active collision:
    1. **Zero-Step Impossibility:** `canFormActivePair .pos .pos = false` (two `.pos`
       fans cannot directly collide in `0` steps).
    2. **Exact Minimum `1`-Step Polarity-Inversion Tightness & Uniqueness:**
       Every trace transforming `⟨.pos, s⟩` into `⟨.neg, s'⟩` requires `≥ 1` step and
       MUST invoke `FanRule.dupApp_arg` (`APP` polarity inversion); conversely, the
       single-step trace `[.dupApp_arg]` achieves `⟨.pos, s⟩ ⇝ ⟨.neg, s⟩` in exact `1` step,
       making `canFormActivePair .pos .neg = true`.
    3. **Exact `lam >< dupNeg` Reverse-Flip Overhead:** Every `.neg → .pos` inversion
       requires `≥ 1` step invoking `FanRule.dupLam_bind` and strictly increments `slot`.
    4. **Exact Scope-Depth Slot-Offset Barrier:** When two independent `.pos` handles
       emitted at base slots `s_x, s_y` meet at an `app` node `u w` from de Bruijn
       depths `d_w, d_u` (so `w` arrives at `s_x + d_w` and `u` flips via `dupApp_arg`
       to `⟨.neg, s_y + d_u⟩`), same-slot `dup_ann` alignment (`s_x + d_w = s_y + d_u`)
       FAILS whenever `s_x = s_y` and `d_w ≠ d_u` (distinct nested lambda-binders!) —
       requiring EITHER a shared binder (`d_w = d_u`) OR asymmetric slot synthesis
       (`s_x + d_w = s_y + d_u` with `s_x ≠ s_y`)! -/
theorem theorem_closed_utlc_polarity_flip_bridge (s s_x s_y d_w d_u : Nat) :
    (canFormActivePair .pos .pos = false ∧ canFormActivePair .pos .neg = true) ∧
    (FanTrace [.dupApp_arg] ⟨.pos, s⟩ ⟨.neg, s⟩) ∧
    (∀ rs s', FanTrace rs ⟨.pos, s⟩ ⟨.neg, s'⟩ → 1 ≤ rs.length ∧ FanRule.dupApp_arg ∈ rs) ∧
    (∀ rs s', FanTrace rs ⟨.neg, s⟩ ⟨.pos, s'⟩ → 1 ≤ rs.length ∧ FanRule.dupLam_bind ∈ rs ∧ s < s') ∧
    ((s_x = s_y → d_w ≠ d_u → s_x + d_w ≠ s_y + d_u) ∧
     (s_x + d_w = s_y + d_u → d_w = d_u ∨ s_x ≠ s_y)) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact FanTrace.cons rfl (FanTrace.nil ⟨.neg, s⟩)
  · intro rs s' h; exact fanTrace_pos_to_neg_requires_dupApp_arg h
  · intro rs s' h; exact fanTrace_neg_to_pos_requires_dupLam_bind h
  · constructor
    · intro hxy hdw heq; omega
    · intro heq
      by_cases hdw : d_w = d_u
      · exact Or.inl hdw
      · exact Or.inr (by omega)

/-! ============================================================================
    PART 4 — Exact Necessary Condition for Super-Linear `W1/W2-IO` Lower Bounds
             on Pure Closed UTLC
    ============================================================================ -/

/-- Parameterized closed-UTLC workload family decomposing total native S8S10 steps
    `u(n) = u_write(n) + u_routing(n) + u_copy(n) + u_other(n)` against query count
    `Q(n)`, addressable handle count `N(n)`, routing depth `logN(n)`, per-query
    information / probe hardness `I_per_query(n)`, and RAM / `W2-IO` lower bound `T_RAM(n)`. -/
structure ClosedUTLCFamily where
  u_write     : Nat → Nat
  u_routing   : Nat → Nat
  u_copy      : Nat → Nat
  u_other     : Nat → Nat
  Q           : Nat → Nat
  logN        : Nat → Nat
  I_per_query : Nat → Nat
  T_RAM       : Nat → Nat

/-- Total native structural S8S10 interactions executed by family `F` at scale `n`. -/
def ClosedUTLCFamily.u (F : ClosedUTLCFamily) (n : Nat) : Nat :=
  F.u_write n + F.u_routing n + F.u_copy n + F.u_other n

/-- Asymptotic super-linearity: `T = ω(u)` means `∀ C, ∃ n, C * u n < T n`. -/
def IsSuperLinear (T u : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ n : Nat, C * u n < T n

/-- Family `F` is routing-tax absorbed at constant `c_r` when degree-3 net routing
    pays `≥ (Q / 2) * logN` native steps and `T_RAM ≤ c_r * (Q * logN)`. -/
def RoutingAbsorbed (F : ClosedUTLCFamily) (c_r : Nat) : Prop :=
  ∀ n : Nat,
    2 ≤ F.Q n ∧
    (F.Q n / 2) * F.logN n ≤ F.u_routing n ∧
    F.T_RAM n ≤ c_r * (F.Q n * F.logN n)

/-- Family `F` is copy-tax absorbed at constants `(c_c, c_s)` when spine duplication
    pays `Q * I_per_query ≤ c_s * u_copy` and `T_RAM ≤ c_c * (Q * I_per_query)`. -/
def CopyAbsorbed (F : ClosedUTLCFamily) (c_c c_s : Nat) : Prop :=
  ∀ n : Nat,
    F.Q n * F.I_per_query n ≤ c_s * F.u_copy n ∧
    F.T_RAM n ≤ c_c * (F.Q n * F.I_per_query n)

/-- **HEADLINE THEOREM 4 (`theorem_utlc_superlinear_lb_necessary_conditions`)**:
    **Exact Necessary Condition for a Super-Linear `W1/W2-IO` Lower Bound on Closed UTLC.**
    For ANY closed-UTLC workload family `F`:
    1. **Routing-Tax Absorption Kills `ω(u)`:** If `RoutingAbsorbed F c_r`, then
       `∀ n, F.T_RAM n ≤ 3 * c_r * F.u n`, hence `¬ IsSuperLinear F.T_RAM F.u`.
    2. **Copy-Tax Absorption Kills `ω(u)`:** If `CopyAbsorbed F c_c c_s`, then
       `∀ n, F.T_RAM n ≤ c_c * c_s * F.u n`, hence `¬ IsSuperLinear F.T_RAM F.u`.
    3. **Simultaneous Necessary Conditions for `T_RAM = ω(u)`:**
       If `IsSuperLinear F.T_RAM F.u`, then `F` MUST simultaneously:
       - (a) **Violate Routing-Tax Absorption:** `∀ c_r, ¬ RoutingAbsorbed F c_r`;
             moreover, whenever `∀ n, F.T_RAM n ≤ c_r * (F.Q n * F.logN n)`,
             we MUST have `IsSuperLinear (fun n => F.Q n * F.logN n) F.u_routing`
             (routing cost `u_routing` beats `Ω(Q · log N)` along a subsequence!).
       - (b) **Violate Copy-Tax Absorption:** `∀ c_c c_s, ¬ CopyAbsorbed F c_c c_s`;
             moreover, whenever `∀ n, F.T_RAM n ≤ c_c * (F.Q n * F.I_per_query n)`,
             we MUST have `IsSuperLinear (fun n => F.Q n * F.I_per_query n) F.u_copy`
             (copy cost `u_copy` beats `Ω(Q · I_per_query)` along a subsequence!).
       - (c) **Generate Super-Linear Query Information Density (`Q · I_q / u → ∞`):**
             Whenever `∀ n, F.T_RAM n ≤ c_info * (F.Q n * F.I_per_query n)`,
             we MUST have `IsSuperLinear (fun n => F.Q n * F.I_per_query n) F.u`! -/
theorem theorem_utlc_superlinear_lb_necessary_conditions (F : ClosedUTLCFamily) :
    (∀ c_r : Nat, RoutingAbsorbed F c_r →
      (∀ n : Nat, F.T_RAM n ≤ 3 * c_r * F.u n) ∧ ¬ IsSuperLinear F.T_RAM F.u) ∧
    (∀ c_c c_s : Nat, CopyAbsorbed F c_c c_s →
      (∀ n : Nat, F.T_RAM n ≤ c_c * c_s * F.u n) ∧ ¬ IsSuperLinear F.T_RAM F.u) ∧
    (IsSuperLinear F.T_RAM F.u →
      (∀ c_r : Nat, ¬ RoutingAbsorbed F c_r) ∧
      (∀ c_c c_s : Nat, ¬ CopyAbsorbed F c_c c_s) ∧
      (∀ c_r : Nat, (∀ n, F.T_RAM n ≤ c_r * (F.Q n * F.logN n)) →
        IsSuperLinear (fun n => F.Q n * F.logN n) F.u_routing) ∧
      (∀ c_c : Nat, (∀ n, F.T_RAM n ≤ c_c * (F.Q n * F.I_per_query n)) →
        IsSuperLinear (fun n => F.Q n * F.I_per_query n) F.u_copy) ∧
      (∀ c_info : Nat, (∀ n, F.T_RAM n ≤ c_info * (F.Q n * F.I_per_query n)) →
        IsSuperLinear (fun n => F.Q n * F.I_per_query n) F.u)) := by
  -- Proof of Part 1: Routing-tax absorption -> linear O(u).
  have hP1 : ∀ c_r : Nat, RoutingAbsorbed F c_r →
      (∀ n : Nat, F.T_RAM n ≤ 3 * c_r * F.u n) ∧ ¬ IsSuperLinear F.T_RAM F.u := by
    intro c_r hR
    have hLin : ∀ n : Nat, F.T_RAM n ≤ 3 * c_r * F.u n := by
      intro n
      have ⟨hQ, hRt, hT⟩ := hR n
      have hQ3 : F.Q n ≤ 3 * (F.Q n / 2) := by omega
      have hRu : F.u_routing n ≤ F.u n := by unfold ClosedUTLCFamily.u; omega
      have hQd : F.Q n * F.logN n ≤ 3 * F.u n := by
        calc F.Q n * F.logN n
            ≤ (3 * (F.Q n / 2)) * F.logN n := Nat.mul_le_mul_right (F.logN n) hQ3
          _ = 3 * ((F.Q n / 2) * F.logN n) := Nat.mul_assoc 3 (F.Q n / 2) (F.logN n)
          _ ≤ 3 * F.u_routing n := Nat.mul_le_mul_left 3 hRt
          _ ≤ 3 * F.u n := Nat.mul_le_mul_left 3 hRu
      calc F.T_RAM n
          ≤ c_r * (F.Q n * F.logN n) := hT
        _ ≤ c_r * (3 * F.u n) := Nat.mul_le_mul_left c_r hQd
        _ = 3 * c_r * F.u n := by rw [← Nat.mul_assoc, Nat.mul_comm c_r 3]
    refine ⟨hLin, fun hSup => ?_⟩
    obtain ⟨n, hn⟩ := hSup (3 * c_r)
    have := hLin n
    omega
  -- Proof of Part 2: Copy-tax absorption -> linear O(u).
  have hP2 : ∀ c_c c_s : Nat, CopyAbsorbed F c_c c_s →
      (∀ n : Nat, F.T_RAM n ≤ c_c * c_s * F.u n) ∧ ¬ IsSuperLinear F.T_RAM F.u := by
    intro c_c c_s hC
    have hLin : ∀ n : Nat, F.T_RAM n ≤ c_c * c_s * F.u n := by
      intro n
      have ⟨hCp, hT⟩ := hC n
      have hCu : F.u_copy n ≤ F.u n := by unfold ClosedUTLCFamily.u; omega
      calc F.T_RAM n
          ≤ c_c * (F.Q n * F.I_per_query n) := hT
        _ ≤ c_c * (c_s * F.u_copy n) := Nat.mul_le_mul_left c_c hCp
        _ ≤ c_c * (c_s * F.u n) := Nat.mul_le_mul_left c_c (Nat.mul_le_mul_left c_s hCu)
        _ = c_c * c_s * F.u n := (Nat.mul_assoc c_c c_s (F.u n)).symm
    refine ⟨hLin, fun hSup => ?_⟩
    obtain ⟨n, hn⟩ := hSup (c_c * c_s)
    have := hLin n
    omega
  -- Proof of Part 3: Super-linear T_RAM forces violation of BOTH taxes + super-linear info density.
  refine ⟨hP1, hP2, fun hSup => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c_r hR; exact (hP1 c_r hR).2 hSup
  · intro c_c c_s hC; exact (hP2 c_c c_s hC).2 hSup
  · intro c_r hT C
    obtain ⟨n, hn⟩ := hSup (c_r * C)
    refine ⟨n, ?_⟩
    have hRu : F.u_routing n ≤ F.u n := by unfold ClosedUTLCFamily.u; omega
    have hTn := hT n
    cases c_r with
    | zero =>
      simp only [Nat.zero_mul] at hTn hn
      omega
    | succ k =>
      have hmul : (k + 1) * (C * F.u_routing n) < (k + 1) * (F.Q n * F.logN n) := by
        calc (k + 1) * (C * F.u_routing n)
            ≤ (k + 1) * (C * F.u n) :=
              Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left C hRu)
          _ = ((k + 1) * C) * F.u n := (Nat.mul_assoc (k + 1) C (F.u n)).symm
          _ < F.T_RAM n := hn
          _ ≤ (k + 1) * (F.Q n * F.logN n) := hTn
      exact Nat.lt_of_mul_lt_mul_left hmul
  · intro c_c hT C
    obtain ⟨n, hn⟩ := hSup (c_c * C)
    refine ⟨n, ?_⟩
    have hCu : F.u_copy n ≤ F.u n := by unfold ClosedUTLCFamily.u; omega
    have hTn := hT n
    cases c_c with
    | zero =>
      simp only [Nat.zero_mul] at hTn hn
      omega
    | succ k =>
      have hmul : (k + 1) * (C * F.u_copy n) < (k + 1) * (F.Q n * F.I_per_query n) := by
        calc (k + 1) * (C * F.u_copy n)
            ≤ (k + 1) * (C * F.u n) :=
              Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left C hCu)
          _ = ((k + 1) * C) * F.u n := (Nat.mul_assoc (k + 1) C (F.u n)).symm
          _ < F.T_RAM n := hn
          _ ≤ (k + 1) * (F.Q n * F.I_per_query n) := hTn
      exact Nat.lt_of_mul_lt_mul_left hmul
  · intro c_info hT C
    obtain ⟨n, hn⟩ := hSup (c_info * C)
    refine ⟨n, ?_⟩
    have hTn := hT n
    cases c_info with
    | zero =>
      simp only [Nat.zero_mul] at hTn hn
      omega
    | succ k =>
      have hmul : (k + 1) * (C * F.u n) < (k + 1) * (F.Q n * F.I_per_query n) := by
        calc (k + 1) * (C * F.u n)
            = ((k + 1) * C) * F.u n := (Nat.mul_assoc (k + 1) C (F.u n)).symm
          _ < F.T_RAM n := hn
          _ ≤ (k + 1) * (F.Q n * F.I_per_query n) := hTn
      exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Corollary 4.1 (`theorem_bounded_info_per_step_blocks_superlinear`)**:
    Formalizes WHY sequential-arrival zero-routing families (Candidates A1, A2, B1, B2, C1)
    still cannot yield `T_RAM = ω(u)` despite bypassing routing tax (`u_routing = 0`) and
    copy tax (`u_read = O(1)` per query): whenever total non-redundant query information
    obeys `Q n * I_per_query n ≤ B * u n` (e.g., `O(1)` bits per query with `Q ≤ u`),
    `T_RAM ≤ c_info * (Q * I_per_query)` unconditionally collapses to `c_info * B * u` (`O(u)`). -/
theorem theorem_bounded_info_per_step_blocks_superlinear
    (F : ClosedUTLCFamily) (B c_info : Nat)
    (hInfo : ∀ n : Nat, F.Q n * F.I_per_query n ≤ B * F.u n)
    (hT : ∀ n : Nat, F.T_RAM n ≤ c_info * (F.Q n * F.I_per_query n)) :
    (∀ n : Nat, F.T_RAM n ≤ c_info * B * F.u n) ∧ ¬ IsSuperLinear F.T_RAM F.u := by
  have hLin : ∀ n : Nat, F.T_RAM n ≤ c_info * B * F.u n := by
    intro n
    calc F.T_RAM n
        ≤ c_info * (F.Q n * F.I_per_query n) := hT n
      _ ≤ c_info * (B * F.u n) := Nat.mul_le_mul_left c_info (hInfo n)
      _ = c_info * B * F.u n := (Nat.mul_assoc c_info B (F.u n)).symm
  refine ⟨hLin, fun hSup => ?_⟩
  obtain ⟨n, hn⟩ := hSup (c_info * B)
  have := hLin n
  omega

/-- **CROWN SYNTHESIS (`theorem_keystone_l1_utlc_absorption_synthesis`)**:
    Master Keystone L1 unification for `Candidate 101` (`s8s10-cdd101`):
    1. Every S8S10 node has total arity `≤ 3` (`auxArity ≤ 2`), forcing degree-3 routing
       absorption `(Q / 2) * d ≤ u` and `T_LB ≤ 3 * c * u` whenever `2 * 2^d ≤ N`.
    2. Every binary `dup` fan-out tree of `Q` independent queries on a `V ≥ c * k` spine
       executes `Q - 1` spine copies, forcing `c * k * Q ≤ u` and absorbing `Ω(k · Q)`.
    3. Bringing two `.pos` fans into a `dupPos >< dupNeg` collision requires exact `≥ 1`
       `dupPos >< app` step, and distinct nested binders (`d_w ≠ d_u`) enforce `s_0 + d_w ≠ s_0 + d_u`.
    4. Any closed-UTLC family yielding `T_RAM = ω(u)` MUST simultaneously beat routing tax,
       beat copy tax, AND emit super-linear query information per native step (`Q · I_q / u → ∞`). -/
theorem theorem_keystone_l1_utlc_absorption_synthesis (F : ClosedUTLCFamily) :
    (∀ t : S8S10Tag, totalArity t ≤ 3 ∧ auxArity t ≤ 2) ∧
    (∀ T : DupTree, T.forks + 1 = T.leaves) ∧
    (canFormActivePair .pos .pos = false ∧
     (∀ s rs s', FanTrace rs ⟨.pos, s⟩ ⟨.neg, s'⟩ → 1 ≤ rs.length ∧ FanRule.dupApp_arg ∈ rs)) ∧
    (IsSuperLinear F.T_RAM F.u →
      (∀ c_r, ¬ RoutingAbsorbed F c_r) ∧
      (∀ c_c c_s, ¬ CopyAbsorbed F c_c c_s) ∧
      (∀ c_info, (∀ n, F.T_RAM n ≤ c_info * (F.Q n * F.I_per_query n)) →
        IsSuperLinear (fun n => F.Q n * F.I_per_query n) F.u)) := by
  have h4 := (theorem_utlc_superlinear_lb_necessary_conditions F).2.2
  refine ⟨theorem_s8s10_degree3_arity, dupTree_forks_add_one, ⟨rfl, ?_⟩, ?_⟩
  · intro s rs s' h; exact fanTrace_pos_to_neg_requires_dupApp_arg h
  · intro hSup
    have ⟨hR, hC, _, _, hI⟩ := h4 hSup
    exact ⟨hR, hC, hI⟩

end S8S10.UTLCRoutingAbsorptionBarrier
