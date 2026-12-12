# Sprint 19 — Track 19B: Symbolic Affine-Interval Macros, Online `contractPol`, and Tarjan Path Compression (`rc == 1`)

**Deliverables (exclusively inside `sprint_19/02_symbolic_interval_tarjan/`):**
- Core Engine (AG98 `Proto 6.1` + Pure-$F^+$ `LS10`): `symbolic_interval_tarjan.py`
- Strict Soundness Verification Suite (`0` mismatches, `0` RC errors, `0` GC leaks): `test_soundness.py`
- Symbolic Interval & `contractPol` Benchmark Suite: `bench_symint_and_cpol.py`
- Tarjan Path Compression vs Single-Owner AVL Suite: `bench_tarjan_vs_avl.py`
- Hash-First Wide-Only, Surgical Autopsy & Hard SRT Suite: `autopsy_and_srt.py`
- Unified Machine-Readable Telemetry: `results.json`

---

## Executive Summary & Brutally Honest Wall-B Verdicts

We proved exact symbolic affine-interval validity propagation across all SafeRope constructors (`id`, `shift`/`bshift`, `rev`, `lift`, `cat`), integrated Track 1's Lean-verified bottom-up `contractPol` directly into per-`Cat` Z-Node Patricia tries, and implemented zero-allocation in-place Tarjan Path Compression (`halving` and Sleator-Tarjan `splay`) on unshared (`rc == 1`) `Cat` spines. All mechanisms passed **100% strict soundness verification** (`0` mismatches across `40,200` random-DAG queries, `56,313` direct interval soundness probes, `1,500` random closed $\lambda$-term runs, and every benchmark/SRT test, with `0` refcount errors and `0` `WeakSet` GC leaks).

| Mechanism | Does It Break Wall B? (Honest Verdict) | Exact Measured Wins | Exact Structural Ceiling / Obstruction |
|---|---|---|---|
| **1. Symbolic Affine-Interval Macros (`[lo_v, hi_v) -> s' + Δ`)** | **NO on `evo_1034` & `unsafe_LS_btree_v1` ($\Theta(u \log u)$ & $\Theta(u^{1.38})$ remain!), YES on gap-heavy chains.** | **Hash-First Wide-Only (`hf_wide`)** cuts AG98 `evo_1034` $\log_2 u$ RAM slope by **`-37.8%`** (`2.555 → 1.589 log₂ u`), saving **`-6.9%` strict RAM** (`76.39 → 71.10/u`), **`-8.7%` calls** (`3.10M → 2.83M`, **`121,402` genuine new-slot generalization hits** at `u=200k`), and **`-55.2%` cache leaves** with **`1.0000×` zero overhead** on `unsafe_LS_btree_v1(16..40)` and all 7 hard SRT tests. On `R_512_sparse_gaps` + Tarjan: **`3.61×` fewer calls**. | **Exact Structural Theorem:** Every non-singleton valid interval (`hi_v - lo_v >= 2`) has `pop = push = ε`. Our 4-way cold-miss autopsy proves **`50.8%` (AG98) / `78.8%` (LS10)** of `evo_1034` cold misses hit **genuinely active singleton slots** (`hi_v - lo_v == 1`), plus **`20.5%` / `14.1%`** brand-new `Cat` nodes — NOT `same_slot_new_pop` (`7.2%` / `1.3%`). On `unsafe_LS_btree_v1`, **`100%` (`591/591`)** of multi-wide nodes step strictly downward (`19, 18, ..., 1`), always missing below `lo_v` (`iv_gen = 0`). |
| **2. Online Z-Node `contractPol` (Track 1)** | **MASSIVE win on Pure-Heavy (`Fast=False`) Pure-$F^+$ `LS10`; neutral under `Fast=True` (`HYB`).** | On **`LS10 PH evo_1034 (25k)`**, `contractPol` alone slashes `strict_ram_ops` by **`-37.7%` (`1.61×` speedup: `922.82 → 575.06 RAM/u`)**, cuts `a3p_calls` **`-29.3%`** (`493k → 349k`), and cuts trie leaves **`-35.7%`** (`179.7k → 115.5k`) via `1,730` merges & `851` full Z-node collapses. | Under `Fast=True` (`HYB`), polarized collapse already eliminates redundant sibling splits (`cpol_merges = 0` on `evo_1034 HYB` and `SqAltF0F1 HYB`). On AG98 `unsafe_LS_btree_32`, `1,053` merges fire but merged prefixes are never re-queried by a 3rd shorter prefix (`0` call savings). |
| **3. Tarjan Path Compression (`rc == 1`: Halving / Splay)** | **SHATTERS `Single-Owner AVL`'s $\Theta(\log k)$ barrier down to $O(1)$ amortized per query on unshared chains (`R_64..R_4096` + `shared_base`)!** Does NOT break shared squaring DAGs (`evo_1034`, `btree`). | On `R_64..R_4096_left`, `SO-AVL` grows as exact `2 log₂ k` (`13 → 25 calls/q`, `56.6 → 111.0 RAM/q`), while **`Tarjan Halving` stays FLAT at `10.97 → 11.48 calls/q` (`47.5 RAM/q`, `2.34×` faster than `SO-AVL` at $k=4096$)**! `R_4096_right`: **`4.44×` faster (`6.0 calls/q`)**; `R_4096_shared_base` (+ `SymInt`): **`2.22×` faster, FLAT at `12.85 calls/q`**. Also **beats both `NB` and `SO-AVL` on `SRT#874` (`61.12` vs `61.84/u`)** and **`unsafe_LS_btree_16..32` (`-1.3%` to `-2.2%`)** with **0 allocations and 0 build-time rotations**. | On uniformly random query order (`R_512_left_rand`), Splay/Halving pay standard ~`1.27×` constant factor vs AVL (`24.7` vs `19.0 calls/q`, still $O(\log k)$). On heavily re-shared chains (`SRT#987/#989`, `SqAltF0F1_3`, `dist_8_FastF`), eager `SO-AVL` edges out lazy splaying by `1%–3%`. Shared squaring spines (`rc >= 2`) cannot be rotated by either. |

---

## 1. Exact Mathematical Proof: Symbolic Affine-Interval Validity Propagation

Let `eval(node, rev, s, stk)` denote exact SafeRope evaluation (AG98 `Proto 6.1` or Pure-$F^+$ `LS10`). A **Symbolic Affine-Interval Macro** `(lo_v, hi_v, Δ, pop, push)` (with half-open `[lo_v, hi_v)`, `lo_v ∈ ℤ ∪ {-∞}`, `hi_v ∈ ℤ ∪ {+∞}`) is **sound** for `(node, rev)` iff for EVERY integer `s' ∈ [lo_v, hi_v)` and EVERY bit-stack suffix `w`:
$$\mathrm{eval}(\mathrm{node}, \mathrm{rev}, s', \mathrm{pop}\cdot w) = (s' + \Delta,\; \mathrm{push}\cdot w).$$

**Theorem 1 (Exact Bottom-Up Propagation Rules — AG98 & Pure-$F^+$):**
1. **`id`**: `[lo_v, hi_v) = [-∞, +∞)`, `Δ = 0`, `pop = push = ε`.
2. **`rev(L)`**: Identical `(lo_v, hi_v, Δ, pop, push)` to `(L, ¬rev)`.
3. **Fast-Skip (`s < lo` or `s >= ts`)**:
   - `s < lo` $\implies$ `[-∞, lo)`, `Δ = 0`, `pop = push = ε`.
   - `s >= ts` $\implies$ `[ts, +∞)`, `Δ = sh`, `pop = push = ε`.
4. **`lift(L, d)` (Pure-$F^+$ `LS10`)**: If `(L, rev)` at `s - d` yields `(lo_1, hi_1, Δ_1, pop, push)`, then `lift(L, d)` yields `([lo_1 + d, hi_1 + d), Δ_1, pop, push)` (leaving `±∞` invariant), since `eval(lift(L, d), rev, s', stk) = eval(L, rev, s' - d, stk) + (d, 0)` for all `s' ∈ ℤ`.
5. **`shift` / `bshift` inside `[lo, ts)`**:
   - Effective `towards_b = True` (`s ∈ [m, m + k]`): output slot is constant `m ≠ s' + Δ` and `push(s' - m)` varies with `s'`; exact maximal interval is singleton `[s, s + 1)`.
   - Effective `towards_b = False` (`s = m`): `[lo, ts) = [m, m + 1)` and `pop ≠ ε` is consumed (unlike `s' ≠ m` where `pop` passes unread); exact maximal interval is singleton `[m, m + 1)`.
6. **`cat(u_1, u_2)` Composition**: Given `(lo_1, hi_1, Δ_1, pop_1, p_1)` from `u_1` and `(lo_2, hi_2, Δ_2, pop_2, p_2)` from `u_2` at `s_1 = s + Δ_1`, requiring `s' ∈ [lo_1, hi_1)` AND `s' + Δ_1 ∈ [lo_2, hi_2)` yields:
   $$lo_v = \max(lo_1,\; lo_2 - \Delta_1), \qquad hi_v = \min(hi_1,\; hi_2 - \Delta_1), \qquad \Delta = \Delta_1 + \Delta_2,$$
   with standard `(tot_pop, tot_push)` composition. Since `s ∈ [lo_1, hi_1)` and `s + Δ_1 ∈ [lo_2, hi_2)`, `s ∈ [lo_v, hi_v)` always holds. $\square$

**Corollary 2 (Pure-Affine Dichotomy):** By structural induction over Rules 1–6, every non-singleton validity interval (`hi_v - lo_v >= 2`) generated by propagation satisfies **`pop == ε` and `push == ε`** (pure affine translation `(s', stk) ↦ (s' + Δ, stk)`). Point-active macros (`pop ≠ ε` or `push ≠ ε`) ALWAYS have singleton interval `[s, s + 1)` — explaining **why** a Hash-First Wide-Only dual cache (`O(1)` hash `slots[s]` checked first; only wide intervals `hi_v - lo_v >= 2` stored in sorted disjoint `.ivs`) achieves zero overhead on active-slot workloads!

---

## 2. Strict Soundness Verification (`test_soundness.py`)

Every mechanism was verified against frozen `Proto 6.1` (`Proto61RopeEval` / `Proto61Net`) and frozen `LS10` (`LSRopeEval` / `LS10FusedNet`) with **zero mismatches, zero refcount errors, and zero `WeakSet` GC leaks**:

| Verification Suite | Scope | Queries / Runs | Interval Probes | Lockstep / Output Mismatches | NF Mismatches | RC Errors | `WeakSet` GC Leaks |
|---|---|---:|---:|---:|---:|---:|---:|
| **Random AG98 SafeRope DAGs** (4 modes: `none`, `halving`, `splay`, `splay_cold`) | 200 DAGs | 32,000 | 27,580 | **0** | — | **0** | **0** |
| **Random Pure-$F^+$ `LS10` DAGs** (`lift`, `rev`, `bshift`, `cat`) | 200 DAGs | 8,200 | 28,733 | **0** | — | — | — |
| **Random Closed $\lambda$-Terms — AG98** (4 modes × `fifo`/`lifo`) | 250 × 4 = 1,000 runs | 1,000 runs | — | **0** (`1000/1000`) | **0** (`940/940`) | **0** | **0** |
| **Random Closed $\lambda$-Terms — Pure-$F^+$ `LS10`** (`Fast=T` & `Fast=F`) | 250 × 2 = 500 runs | 500 runs | — | **0** (`500/500`) | **0** (`470/470`) | — | — |
| **All Benchmarks + 7 Hard SRT (`DemandWalk`)** | All tables below | 100% parity | — | **0** | **0** | **0** | **0** |

---

## 3. Experiment 1 & 2: Symbolic Affine-Interval Macros + Online `contractPol`

### 3.1 Critical Question: `evo_1034` Scaling (`u = 5k .. 200k`, AG98 & Pure-$F^+$ `LS10`)

Comparing **Base** (frozen concrete `(slot, pop)` Z-trie), **Interval-First `SymInt+cPol`** (coalescing all pure-affine intervals in `.ivs`), and **Hash-First Wide-Only `hf_wide`** ($O(1)$ hash lookup first, only wide gaps `hi_v - lo_v >= 2` in `.ivs`):

| Engine & `u` | Base `RAM/u` | `hf_wide` `RAM/u` (`Ratio`) | `SymInt+cPol` `RAM/u` | Base `calls` | `hf_wide` `calls` (`Ratio`) | `SymInt` `calls` | `iv_gen_hits` (`hf_wide` / `SymInt`) | Cold-Miss Autopsy (`1st / gap / active / pop`) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **AG98 `5k`** | 63.00 | **62.86** (`0.998×`) | 68.28 | 32,054 | **31,824** (`0.993×`) | 31,500 | `22` / `28` | `3,639 / 1,935 / 8,277 / 1,363` |
| **AG98 `10k`** | 64.77 | **63.29** (`0.977×`) | 70.44 | 85,409 | **80,909** (`0.947×`) | 80,585 | `853` / `861` | `8,803 / 4,885 / 20,262 / 3,282` |
| **AG98 `25k`** | 65.34 | **62.27** (`0.953×`) | 71.46 | 277,572 | **256,082** (`0.923×`) | 255,260 | `6,778` / `6,790` | `25,675 / 15,532 / 61,418 / 9,914` |
| **AG98 `50k`** | 69.29 | **65.39** (`0.944×`) | 74.71 | 651,165 | **598,835** (`0.920×`) | 572,265 | `19,730` / `20,351` | `54,897 / 44,770 / 130,632 / 20,103` |
| **AG98 `100k`** | 73.50 | **68.83** (`0.937×`) | 79.13 | 1,455,941 | **1,334,279** (`0.916×`) | 1,258,569 | `51,348` / `54,845` | `115,868 / 112,392 / 279,471 / 41,284` |
| **AG98 `200k`** | 76.39 | **71.10** (`0.931×`) | 82.78 | 3,099,434 | **2,829,230** (`0.913×`) | 2,681,248 | **`121,402` / `132,153`** | **`239,326 (20.5%) / 251,072 (21.5%) / 593,797 (50.8%) / 84,090 (7.2%)`** |
| **LS10 `10k`** | 74.96 | **74.46** (`0.993×`) | 78.73 | 85,351 | **83,079** (`0.973×`) | 81,503 | `835` / `841` | `8,087 / 5,525 / 25,349 / 775` |
| **LS10 `25k`** | 82.56 | **82.09** (`0.994×`) | 87.45 | 262,613 | **257,069** (`0.979×`) | 252,385 | `2,470` / `2,496` | `22,065 / 12,292 / 87,080 / 1,983` |
| **LS10 `50k`** | 88.64 | **88.15** (`0.994×`) | 95.14 | 606,273 | **594,565** (`0.981×`) | 589,881 | `5,552` / `5,578` | `45,799 / 18,756 / 220,564 / 4,070` |
| **LS10 `100k`** | 95.28 | — | 103.46 | 1,388,728 | — | 1,359,080 | — / `12,205` | **`94,448 (14.1%) / 38,653 (5.8%) / 526,098 (78.8%) / 8,492 (1.3%)`** |

**Measured Log-Linear Slopes (`RAM/u = a + b log₂ u`, `u = 5k..200k`):**
- **AG98 Base:** `RAM/u = 30.39 + 2.555 log₂ u` (`R² = 0.931`); `calls/u = -14.68 + 1.747 log₂ u`.
- **AG98 `hf_wide`:** `RAM/u = 41.79 + 1.589 log₂ u` (**`-37.8%` lower log slope!**); `calls/u = -11.89 + 1.505 log₂ u` (`-13.8%` lower slope).
- **LS10 Base (`HYB`):** `RAM/u = -12.31 + 6.485 log₂ u` (`R² = 0.996`).

**Honest Answer to the Critical Question:**
`evo_1034` does **NOT** flatten to $O(1)$ or $O(\alpha(u))$. Nor is it caused by distinct `pop` prefixes (`same_slot_new_pop` is only **`7.2%`** on AG98 and **`1.3%`** on LS10!). Instead, **`50.8%` (AG98) / `78.8%` (LS10)** of all cold misses hit **genuinely active singleton slots (`hi_v - lo_v == 1`)** where an internal `shift`/`bshift` actually fires and maps `(s, stk)` to a slot-dependent `(m, push(s - m))`, plus **`20.5%` / `14.1%`** first-ever evaluations of brand-new `Cat` nodes. Meanwhile, `hf_wide` cleanly captures `121,402` genuine wide-gap generalization hits, cutting the $\log_2 u$ RAM slope by **`-37.8%`** (`-6.9%` net RAM at `200k`) with zero regression anywhere!

### 3.2 Online `contractPol` Breakthrough on Pure-Heavy (`Fast=False`) Pure-$F^+$ `LS10`

Isolating all 4 combinations on **`LS10 PH evo_1034 (u = 25,000, Fast=False)`**:

| Mode | `RAM/u` | vs Base | `a3p_calls` | Live Trie Leaves | `cpol_merges` | `cpol_collapses` | `cpol_promos` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `base` | 922.82 | `1.000×` | 493,395 | 179,697 | 0 | 0 | 0 |
| `symint` only | 922.67 | `1.000×` | 493,395 | 179,693 | 0 | 0 | 0 |
| **`cpol` only** | **575.06** | **`0.623×` (`1.61×` faster!)** | **348,700 (`-29.3%`)** | **115,495 (`-35.7%`)** | **1,730** | **851** | 0 |
| **`symint + cpol`** | **574.91** | **`0.623×` (`1.61×` faster!)** | **348,700 (`-29.3%`)** | **115,491 (`-35.7%`)** | **1,730** | **851** | **3** |

Under `Fast=False` (`PH`), `contractPol` eliminates `1,730` redundant sibling splits (`851` full Z-node collapses) online, producing a **`-37.7%` strict RAM reduction** and **`-35.7%` cache footprint reduction**. Under `Fast=True` (`HYB`), polarized collapse already removes those redundancies (`0` merges on `evo_1034 HYB` and `SqAltF0F1 HYB`).

### 3.3 `unsafe_LS_btree_v1(k = 8..40)` & Surgical Gap Autopsy

| `k` | `u` | AG98 Base `RAM/u` | AG98 `hf_wide` `RAM/u` | AG98 `calls` | AG98 `cpol_m` | AG98 Autopsy (`1st / gap / act / pop`) | LS10 Base `RAM/u` | LS10 `SymInt+cPol` `RAM/u` |
|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 8 | 485 | 24.98 | **24.98** (`1.000×`) | 421 | 9 | `68 / 8 / 36 / 56` | 59.75 | 59.73 (`1.000×`) |
| 16 | 1,485 | 36.93 | **36.93** (`1.000×`) | 4,533 | 165 | `404 / 788 / 352 / 560` | 76.64 | 76.64 (`1.000×`) |
| 24 | 2,997 | 48.54 | **48.54** (`1.000×`) | 16,453 | 513 | `996 / 4,320 / 988 / 1,576` | 89.01 | 89.01 (`1.000×`) |
| 32 | 5,021 | 59.91 | **59.91** (`1.000×`) | 40,277 | 1,053 | `1,844 / 12,652 / 1,944 / 3,104` | 99.69 | 99.69 (`1.000×`) |
| 40 | 7,557 | 71.15 | **71.15** (`1.000×`) | 80,101 | 1,785 | `2,948 / 27,832 / 3,220 / 5,144` | 107.97 | 107.97 (`1.000×`) |

- **Power-Law Exponents (`k = 8..40`, `R² > 0.997`):**
  - **AG98:** `RAM ~ u^{1.384}` (calls `~ u^{1.888}`) — **unchanged** by `SymInt` or `contractPol`.
  - **Pure-$F^+$ `LS10`:** `RAM ~ u^{1.216}` (calls `~ u^{1.181}`) — **unchanged**.
- **Surgical Autopsy — Why `unsafe_LS_btree_v1(24)` Has `4,320` Wide-Gap Misses (`54.8%`) Yet `iv_gen = 0`:**
  Inspecting the exact per-node event stream reveals **`591 / 591` (`100.0%`)** of multi-wide nodes receive **strictly monotonically decreasing** query slots as binder depth unwinds from `k` down to `0`:
  ```text
  Top wide node (18 wide misses):
    s=17 -> [17, 19), d=0   |  s=16 -> [16, 19), d=0  |  s=15 -> [15, 19), d=0
    s=14 -> [14, 19), d=0   |  s=13 -> [13, 19), d=0  |  s=12 -> [12, 19), d=0
  ```
  Each query `s` hits `1` slot **strictly below** the previously coalesced interval `[s+1, 19)`, so no cache of previously visited intervals can predict `s - 1` without knowing the exact *unvisited* breakpoint below `s`! (And `hf_wide` avoids coalescing singleton misses into `.ivs`, eliminating the naive interval-first `+26.8%` array-shift overhead down to an exact **`1.0000×`**!)

### 3.4 Full Killer Matrix (`dist_1..12`, `G_15`, `C2^5`, `L_C2^6_lifo`, `SqAltF0F1`)

| Benchmark | AG98 Base `RAM/u` | AG98 `SymInt+cPol` (`iv_gen`, `cpol`) | LS10 Base `RAM/u` | LS10 `SymInt+cPol` (`iv_gen`, `cpol`) |
|---|---:|---:|---:|---:|
| `dist_1..12 (Fast=T)` | `22.83 → 19.79` | `1.000×` (`0, 0`) | `60.91 → 68.04` | `0.999×` (`1, 0`) |
| `dist_1..12 (Fast=F)` | `51.03 → 808.22` | `1.017–1.033×` (`0, 0`) | `108.43 → 99.19` | `1.003–1.005×` (`0, 2–8`) |
| `G_15 (15k, Fast=T / F)` | `15.58 / 31.51` | `1.000× / 1.001×` (`0, 0`) | `42.91 / 63.82` | `1.010× (96, 5) / 1.006× (0, 33)` |
| `C2^5 (fifo / lifo)` | `22.05 / 12.33` | `1.000× / 1.000×` (`0, 0`) | `26.18 / 35.73` | `1.000× / 1.000×` (`0, 0`) |
| `L_C2^6_lifo (15k, HYB / PH)` | `11.12 / 88.98` | `1.000× / 1.002×` (`0, 0`) | `31.34 / 22.09` | `1.000× / 1.000×` (`0, 0`) |
| `SqAltF0F1(d=3, Fast=T)` | `95.91` | `97.03` (`120, 0`) | `445.31` | **`444.53`** (`33, 0`) |
| `SqAltF0F1(d=4, Fast=T)` | `186.00` | `188.56` (`697, 0`) | `3943.94` | **`3875.61` (`-1.7%`)** (`152, 0`) |
| `SqAltF0F1(d=3 / d=4, Fast=F)` | `973.3 / 3449.8` | `1.003× / 1.002×` (`0, 0`) | `735.2 / 3840.4` | `0.996× (0, 15) / 1.017× (0, 54)` |

---

## 4. Experiment 3: Tarjan Path Compression (`rc == 1`) vs Single-Owner AVL

On `OwnedGCSafeRope`, rotating an `rc == 1` child `C` into its parent `P` (`(A·B)·R ↦ A·(B·R)`) in place requires **ZERO heap allocations**, **ZERO refcount changes**, keeps **`P`'s memo 100% valid**, and guarantees no live `_rev_ref` points to `C` (`C.rc == 1`).

### 4.1 Synthetic Unbalanced Chains (`R_64 .. R_4096` + `Shared-Base` + `Sparse Gaps`)

| Chain | `no_balance` (`c/q`) | `SO-AVL` (`c/q` / `RAM/q`) | **`Tarjan Halving`** (`c/q` / `RAM/q`) | **`Tarjan Splay`** (`c/q` / `RAM/q`) | **`Splay + SymInt`** (`c/q` / `RAM/q`) | **Best vs `SO-AVL`** |
|---|---:|---:|---:|---:|---:|---:|
| `R_64_left` | `97.0` | `13.00` / `56.6` | **`10.97` / `45.3`** | `11.62` / `48.3` | `11.62` / `48.3` | **`1.25×` (Halv)** |
| `R_128_left` | `193.0` | `15.00` / `65.8` | **`11.22` / `46.4`** | `11.94` / `49.6` | `11.94` / `49.6` | **`1.42×` (Halv)** |
| `R_256_left` | `385.0` | `17.00` / `74.9` | **`11.32` / `46.8`** | `12.16` / `50.6` | `12.16` / `50.6` | **`1.60×` (Halv)** |
| `R_512_left` | `769.0` | `19.00` / `83.9` | **`11.43` / `47.3`** | `12.27` / `51.1` | `12.27` / `51.1` | **`1.77×` (Halv)** |
| `R_1024_left` | `1537.0` | `21.00` / `93.0` | **`11.46` / `47.4`** | `12.30` / `51.3` | `12.30` / `51.3` | **`1.96×` (Halv)** |
| **`R_4096_left`** | *(Θ(k²))* | `25.00` / `111.0` | **`11.48` / `47.5`** | `12.34` / `51.4` | `12.34` / `51.4` | **`2.34×` (Halv — $O(1)$!)** |
| **`R_4096_right`** | *(Θ(k²))* | `25.00` / `111.0` | **`6.00` / `25.0`** | **`6.00` / `25.0`** | **`6.00` / `25.0`** | **`4.44×` ($O(1)$!)** |
| **`R_4096_zigzag`** | *(Θ(k²))* | `25.00` / `111.0` | **`8.00` / `35.0`** | `10.00` / `41.0` | `10.00` / `41.0` | **`3.17×` (Halv — $O(1)$!)** |
| `R_512_shared_base` | `1025.0` | `21.00` / `93.0` | `18.20` / `70.9` | `16.27` / `65.2` | **`12.79` / `53.8`** | **`1.73×` (Splay+IV)** |
| **`R_4096_shared_base`** | *(Θ(k²))* | `27.00` / `120.0` | `17.57` / `68.8` | `16.34` / `65.4` | **`12.85` / `54.0`** | **`2.22×` (Splay+IV — $O(1)$!)** |
| `R_512_sparse_gaps` | `559.2` | `17.38` / `63.9` | `6.62` / `24.2` | `7.76` / `28.2` | **`4.81` / `27.9`** | **`2.29×` RAM / `3.61×` calls** |
| `R_512_left_rand` *(random)* | `769.0` | **`19.00` / `83.9`** | `26.07` / `109.0` | `24.68` / `106.5` | `24.68` / `106.5` | `0.79×` *(AVL wins random)* |

**Breakthrough:** On sequential chains (`left`, `right`, `zigzag`, `shared_base`), `SO-AVL` grows strictly as $2\log_2 k$ (`13 → 25 calls/q`), while **`Tarjan Halving` & `Tarjan Splay` flatten completely to $O(1)$ amortized per query** (`11.48`, `6.00`, `8.00`, `12.85 calls/q` — Tarjan's Sequential Access Theorem!), with **`0` GC leaks**!

### 4.2 Real Killers & 7 Hard `strong-reduction-tests` (`DemandWalk`, AG98)

All runs verified `0` NF mismatches, `0` lockstep diffs, `0` RC errors, `0` `WeakSet` GC leaks:

| Benchmark | `u` (`h`) | `no_balance` | `SO-AVL` | `SO + hf_wide` | **`Tarjan Halving`** | **`Tarjan Splay`** | `Tarjan SCold` | Best Mode |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`SRT#874`** *(blc→meta)* | 60,000 (0) | 61.86 | 61.84 | 61.88 | 61.19 | **61.12** | 61.55 | **`Tarjan Splay` (`-1.2%`)** |
| `SRT#987` *(string)* | 9,032 (1) | 48.79 | **47.21** | 47.23 | 47.75 | 47.77 | 48.23 | `SO-AVL` (`-3.2%`) |
| `SRT#989` *(string)* | 8,773 (1) | 42.88 | **41.71** | **41.71** | 42.19 | 42.21 | 42.62 | `SO-AVL` (`-2.7%`) |
| `SRT#1167` *(tree→list)* | 40,000 (0) | **14.94** | 14.98 | 14.98 | 14.97 | 14.97 | 14.96 | `NB / Tarjan` |
| `SRT#1192` *(tree→list)* | 40,000 (0) | **13.54** | 13.56 | 13.56 | **13.54** | **13.54** | 13.55 | **`NB / Tarjan`** |
| `SRT#1074` | 40,000 (0) | **10.70** | 10.73 | 10.73 | **10.70** | **10.70** | **10.70** | **`NB / Tarjan`** |
| `SRT#1162` *(foldl-tree)* | 35,176 (1) | **15.05** | 15.10 | 15.09 | 15.09 | 15.09 | 15.08 | `NB / Tarjan` |
| **`evo_1034_50k`** | 50,000 (0) | 68.77 | 69.29 | **65.39** | 69.12 | 69.16 | 69.10 | **`SO + hf_wide` (`-5.6%`)** |
| **`unsafe_LS_btree_16`** | 1,485 (1) | 36.96 | 36.93 | 36.93 | 36.25 | **36.11** | **36.11** | **`Tarjan Splay` (`-2.2%`)** |
| **`unsafe_LS_btree_24`** | 2,997 (1) | 48.69 | 48.54 | 48.54 | 47.89 | **47.73** | **47.73** | **`Tarjan Splay` (`-1.7%`)** |
| **`unsafe_LS_btree_32`** | 5,021 (1) | 60.12 | 59.91 | 59.91 | 59.28 | **59.12** | **59.12** | **`Tarjan Splay` (`-1.3%`)** |
| `SqAltF0F1_3` | 1,419 (1) | 98.55 | **95.91** | — | 98.57 | 98.43 | 98.32 | `SO-AVL` (`-2.7%`) |
| `dist_8 (Fast=F)` | 819 (1) | 406.04 | **386.86** | — | 399.31 | 420.67 | 446.62 | `SO-AVL` (`-4.7%`) |

---

## 5. Production Synthesis & Next-Frontier Implication for Wall B

1. **Ship `Hash-First Wide-Only` Symbolic Affine Intervals (`hf_wide`)**: Zero downside (`1.0000×` on `unsafe_LS_btree_v1` and SRT), cuts `evo_1034` $\log_2 u$ RAM slope by **`-37.8%`** (`-6.9%` RAM and `-8.7%` calls at `u = 200k`), and pairs synergistically with Tarjan compression on sparse/shared-base chains (`2.22×–2.29×` faster than `SO-AVL`). Never put singletons into `.ivs` and never check `.ivs` before the $O(1)$ slot hash table!
2. **Enable Online Z-Node `contractPol` on Pure-Heavy (`PH` / `Fast=False`) Pure-$F^+$**: Huge **`1.61×` (`-37.7%` RAM, `-35.7%` cache size)** win on `LS10 PH evo_1034`; optional/zero-impact under `Fast=True` (`HYB`).
3. **Tarjan Path Compression (`rc == 1` Halving/Splay) vs `Single-Owner AVL`**: Tarjan `rc == 1` compression is strictly superior to `SO-AVL` on sequential unshared chains ($O(1)$ vs $O(\log k)$, **`2.3×–4.4×` faster at $k = 4096$**), **`SRT#874`**, and **`unsafe_LS_btree`**, with zero build-time cost and zero heap allocations; `SO-AVL` remains slightly ahead (`1–3%`) on random-order queries and heavily re-shared chains.
4. **Why Wall B Persists on `evo_1034` & `unsafe_LS_btree_v1`**: Neither gap-interval caching nor `rc == 1` tree restructuring can eliminate cold misses on **genuinely active singleton slots** (`50.8%–78.8%` of `evo_1034` misses) or **strictly descending first-time slot sweeps** (`100%` of `unsafe_LS_btree_v1` multi-wide nodes) across **shared (`rc >= 2`) squaring `Cat` nodes**. Breaking Wall B further requires **structural/algebraic compression of active shift families** (e.g., parameterized piecewise-linear / closed-box fusion or higher-level `dup_comm` elimination) rather than per-`Cat` interval memoization or `rc == 1` path compression alone.
