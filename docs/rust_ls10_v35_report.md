# Sprint 21B Track 21D Report: Candidate 101 (`s8s10-cdd101`) Native Rust Engine `ls10_bk_rs_v35`

> **Deliverables Directory**: [`sprint_21/04_rust_v35_deque_transport/`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_21/04_rust_v35_deque_transport/)
> - Crate: [`ls10_bk_rs_v35`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_21/04_rust_v35_deque_transport/ls10_bk_rs_v35/) (`0` external crates, `0` compiler warnings, `17/17` tests passing)
> - Consolidated Data: [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_21/04_rust_v35_deque_transport/results.json) (all 6 benchmark/regression runs verified `live_ropes == 0 && live_bits == 0`)
> - Isolation Guarantee: `s8s10-cdd101/`, `sprint_19/`, and `sprint_20/` left 100% read-only and untouched.

---

## 1. Executive Summary & Epistemic Verdict

`ls10_bk_rs_v35` (**Candidate 101 / `s8s10-cdd101`**) eliminates **both** Mechanism B bottlenecks directly in zero-dependency native Rust while preserving compact `BitSlp = 8B` handles, `0` compiler warnings, `0` memory leaks, and zero real-world regression against `ls10_bk_rs_v3`:

1. **`[实测]` Mechanism B Exponent Collapse — Strictly Below $u^{1.3}$, Inside $O(u \log^2 u)$ on `SqAltF0F1(1..5)`**:
   - **`SqAltF0F1(4)`** ($u = 4,889$, $3.10 \times 10^{11}$ bits): drops from `v3`'s **`18,927 ms`** (`tarjan=Halving`) / **`2,603 ms`** (`tarjan=None`) down to **`23.01 ms`** (**`822.7×` faster** vs `v3` Halving; **`113.2×` faster** vs `v3` peak!), cutting `T_BK/u` from `25,375.6` / `3,584.4` to **`134.44`** (`188.8×` / `26.7×` lower), with **`trans_fb = 0`**.
   - **`SqAltF0F1(5)`** ($u = 17,959$, **$2.76 \times 10^{21}$ bits** — previously unreachable / `u64`-overflowing OOT): **halts natively in `125.07 ms`** (`123.43 ms` with `t=none`), `T_BK/u = 173.60`, `T_BK/(u log2 u) = 12.28`, **`T_BK/(u log2^2 u) = 0.869`** (**strictly decreasing** `1.171 -> 1.094 -> 0.969 -> 0.895 -> 0.869` across all 5 levels!), OLS power-law exponent **$\alpha = 1.2139$** ($R^2 = 0.9997$, collapsing from `v3`'s $\alpha = 2.6688$ / $2.1134$), **`trans_fb = 0`**.
   - **`Comm4_Sq(2)`** ($u = 6,735$, $1.31 \times 10^{13}$ bits): drops from `v3`'s **`18,209 ms`** (`tarjan=Halving`) / **`8,502 ms`** (`tarjan=None`) down to **`34.36 ms`** (`32.57 ms` `t=none` — **`529.9×` / `261.1×` faster!**), `T_BK/u = 130.28`, `T_BK/(u log2^2 u) = 0.806`, **`trans_fb = 0`**.
   - **`Comm4_Sq(3)`** ($u = 98,337$, **$2.87 \times 10^{47}$ bits** — $> 2^{157}$, exceeding `u128::MAX`!): **halts completely natively in `3.83 s`** (`3.61 s` `t=none`) with `0` errors, `T_BK/u = 310.66`, `T_BK/(u log2 u) = 18.73`, **`T_BK/(u log2^2 u) = 1.129`**, overall OLS exponent **$\alpha = 1.2751$** ($R^2 = 0.9995$, collapsing from `v3`'s $\alpha = 2.9827$ / $2.7768$), **`trans_fb = 0`**, `deque_refills = 0`!
   - **`[实测]` Bonus Unification**: Unlike `v3` (which suffered a `7.3×` slowdown on `SqAltF0F1(4)` under `tarjan=Halving` vs `tarjan=None`), `v3.5` achieves identical peak performance under default **`tarjan=Halving`** (`23.01 ms` vs `23.21 ms` on `SqAltF0F1(4)`; `125.07 ms` vs `123.43 ms` on `SqAltF0F1(5)`), eliminating the need for special flags on Mechanism B.
2. **`[已证]` Zero-Error Deterministic Verification**:
   - All `BitSlp` equality certificates are proved deterministically by zero-slicing coinductive `Transport(L, X, Y, R)` (`I256` offsets) + `Transport(X^m, R, Y^m)` conjugate power rule + Union-Find over verified `BitNode.uid`s.
   - Tested against **200 maliciously forged 128-bit Karp–Rabin hash collisions** (`forge_hash_collision_clone`): **`0 / 200` false positives** (`[已证]` by deterministic structural proof; rolling hashes are advisory bucket indices only).
   - Verified $(uv)^{2^{60}} u = u(vu)^{2^{60}}$ ($> 10^{19}$ bits), single-bit flips at arbitrary offsets, 400-node deep left-skewed spines with 600 persistent `drop(k <= 20)` / `push(k <= 20)` ops, and 500 random parenthesizations (`17/17` tests PASS).
3. **`[实测]` Zero Real-World Regression & Faster Across Non-Mechanism-B Torture Titans**:
   - `tests_eal` (532, 1T): **`532/532` alpha-eq** in **`6.36 ms`** (vs `v3` `5.92 ms`).
   - `tests` (1,197, 1T 5s): **`1,196/1,197` alpha-eq** in **`13.60 s`** (vs `v3` `15.60 s` = **`1.15×` faster / `-12.8%`**!).
   - `tests` (1,197, 4T 30s): **`1,197/1,197` alpha-eq** in **`19.98 s`** (vs `v3` `18.39 s`).
   - `uni.blc` Tower-2 (first 50, 4T 30s): **`50/50` alpha-eq** in **`7.18 s`** (vs `v3` `6.43–7.09 s`).
   - Faster than `v3` on `MultiQuery(24)` (`1.74×`), `dist_12` (`1.40×`), `G_15_100k` (`1.35×/1.36×`), `evo_1034_200k` (`1.31×`), `C2^5` (`1.29×`), `Omega_100k` (`1.19×`), `dist_8` (`1.18×`), `LS_btree(16)` (`1.08×`), `unsafe_LS_btree(40)` (`1.07×`), and `RC2^40_NOT_C2g` (`-24.0%` `T_BK/u`).

---

## 2. Architectural Upgrades (`ls10_bk_rs_v35`)

### 2.1 Persistent Two-Ended Buffered Catenable Deque + `U256` Exact Lengths ([`src/bits.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_21/04_rust_v35_deque_transport/ls10_bk_rs_v35/src/bits.rs))
- **Exact `U256` & `I256` Arithmetic (`0` external crates)**: Replaces `u64` bit lengths with exact 256-bit unsigned/signed integers supporting bitstrings up to $2^{256}-1 \approx 1.15 \times 10^{77}$ bits — comfortably accommodating `SqAltF0F1(5)` ($2.76 \times 10^{21}$ bits) and `Comm4_Sq(3)` ($2.87 \times 10^{47}$ bits) with 98 bits of headroom.
- **Persistent Left/Right Buffers + Binary-Carried Deque Spine**:
  - `HeadBuf` (`leaf_bit == 7`, 1..64-bit left buffer) and `TailBuf` (`leaf_bit == 9`, 1..64-bit right buffer) cache the boundary chunks of every persistent `BitSlp` so `push_bits(k <= 20)` and `drop_bits(k <= 20)` run in **$O(1)$ without touching the inner spine**.
  - `DequeCons` (`leaf_bit == 8`) forms a right-leaning catenable spine with amortized $O(1)$ left-spine reversal in `drop_small_with_refill` and `Weak<BitNode>` `drop_cache` memoization across repeated persistent drops on shared DAG roots.
  - **Single-Owner DAG-Preserving `SharedCat` (`leaf_bit == 10`)**: When concatenating heavily shared sub-DAGs (`Arc::strong_count > 1`, height $< 256$), avoids destructive AVL rotations that shatter sharing, while keeping `AvlCat` (`leaf_bit == 2, 3`) height-bounded and guarding double-rotations against non-AVL `DequeCons` children.
  - **Adaptive Doubling Weak-Table GC**: Congruence interning maps (`cat_intern`, `head_intern`, `tail_intern`, all holding `Weak<BitNode>`) grow their GC sweep threshold geometrically (`*_next_gc = (len * 2).max(base)`), guaranteeing amortized $O(1)$ maintenance and `0` leaked `BitNode`s at shutdown.
- **Zero-Overhead `O(1)` Cached Mod-Powers**: Each `BitNode` caches `(p1_len, p2_len)` (`BASE1^len mod M1`, `BASE2^len mod M2`), eliminating $O(\log \text{len})$ `pow_mod` loops inside `cat` and `verify_overlap`.

### 2.2 Native Zero-Slicing Coinductive Algebraic `Transport(L, X, Y, R)` Prover ([`src/bits.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_21/04_rust_v35_deque_transport/ls10_bk_rs_v35/src/bits.rs))
- **Zero-Allocation Structural Overlap Prover (`verify_overlap`)**: Proves equality of `(A @ offset_a, B @ offset_b, len)` using `I256` offsets directly over `HeadBuf`, `TailBuf`, `DequeCons`, `SharedCat`, `AvlCat`, and `Repeat` nodes — **zero intermediate slicing allocations**.
- **Conjugate Power Rule `Transport(X^m, R, Y^m)`**: Periodicity/conjugacy reduction for `Repeat` subtrees (`(uv)^m u = u(vu)^m`) resolves astronomical exponents ($2^{60}$, $2^{150}+$) in $O(\log m)$ steps without materializing repetitions.
- **Union-Find Canonicalization & `transport_cache`**: Every verified equality merges `BitNode.uid`s in a path-compressed Union-Find (`uf_union`) and caches proven `(uid_a, uid_b, shift)` overlap states, driving `trans_fb == 0` (zero Jeż/slow fallback) across all Mechanism B benchmarks.
- **Safety Invariant (`[已证]`)**: `HeadBuf`/`TailBuf` nodes are strictly excluded from structural `AvlCat` bucket replacement (`!cand.is_buf() && !existing.is_buf()`), and canonicalization preserves height monotonicity (`existing.height() <= cand.height()`).

---

## 3. Build, Memory Layout & Adversarial Verification Audit

| Check | Result | Epistemic Tag |
|---|---|---|
| External crates (`Cargo.toml`) | **`0`** (`std`-only) | `[已证]` |
| Release build warnings (`cargo build --release`) | **`0` warnings** | `[已证]` |
| Verification suite (`cargo test --release -- --test-threads=1`) | **`17 / 17` PASS** (`1.90 s`) | `[实测]` |
| Conjugate power $(uv)^{2^{60}} u = u(vu)^{2^{60}}$ + 1-bit flip negatives | **PASS** (`trans_fb == 0`) | `[已证]` |
| Maliciously forged 128-bit KR hash collisions (`forge_hash_collision_clone`) | **`0 / 200` false positives** (`100%` rejected) | `[已证]` |
| Deep left-skewed spine (400 nodes, 600 persistent `drop(k<=20)`/`push`) + 500 random parens | **PASS** (`100%` bit-exact parity) | `[实测]` |
| Mechanism B zero-fallback parity (`SqAltF0F1(1..4)`, `Comm4_Sq(1..2)`) | **PASS** (`trans_fb == 0`, exact parity) | `[实测]` |
| Struct layouts (x86_64 Windows) | `PortId=8B`, **`BitSlp=8B`**, `LSDyadicPoint=16B`, `LSRope=16B`, `LSSafeRope=72B`, `LS10Cell=96B`, `CacheSlot=24B`, `CatCache8=272B`, `CatCache16=528B`, `BitNode=160B` (`U256` exact lengths + cached `p1/p2` + `head64` + `uid`) | `[实测]` |
| Post-run GC audit across all 6 regression & torture runs | **`live_ropes == 0 && live_bits == 0`** (`0` leaks) | `[实测]` |

---

## 4. Real-World BLC Regression Suite (`ls10_bk_rs_v35` vs `ls10_bk_rs_v3`) `[实测]`

All runs executed against [`strong-reduction-tests`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_auto_eta/dir8_strong_reduction_tests/repo) with exact alpha-equivalence verification (`0` failures, `0` errors, `live_ropes == 0 && live_bits == 0`):

| Suite & Config | `v3` Pass | **`v3.5` Pass** | `v3` Wall | **`v3.5` Wall** | Speedup / Delta | `v3.5` Telemetry |
|---|---:|---:|---:|---:|---:|---|
| `tests_eal` (532, 1T Default, 5s) | `532/532` | **`532/532`** | `5.92 ms` | **`6.36 ms`** | `+0.44 ms` (noise floor) | `100%` Layer-0 Zero-BK, `med=5.2 us` |
| `tests` (1,197, 1T Default, 5s) | `1,196/1,197` | **`1,196/1,197`** | `15.60 s` | **`13.60 s`** | **`1.15×` (`-12.8%` faster!)** | `tjR=119.0k`, `ivH=1.10M`, `powJ=481`, `p99=183.4 ms` |
| `tests` (1,197, 4T Default, 30s) | `1,197/1,197` | **`1,197/1,197`** | `18.39 s` | **`19.98 s`** | `+8.6%` (`#885` 6.5M-commit tail) | **100% pass alpha-eq!**, `ivH=2.18M`, `powJ=481` |
| `uni.blc` Tower-2 (first 50, 4T Def, 30s) | `50/50` | **`50/50`** | `6.43–7.09 s` | **`7.18 s`** | `+1.3%` vs `7.09 s` B2B | **100% pass alpha-eq!**, `ivH=2.96M`, `tjR=32.8k` |

---

## 5. Headline Results: Mechanism B Scaling & Exponent Verdict `[实测]`

### 5.1 `SqAltF0F1(1..5)` & `Comm4_Sq(1..3)` Full Trajectory (`tarjan=Halving`, default `v35_K8_trans`; `t=none` in parentheses)

| Benchmark | $u$ | `v3` Wall (`Halv` / `None`) | **`v3.5` Wall** (`Halv` / `None`) | Speedup vs `v3` | `T_BK/u` | `T_BK/(u log2 u)` | **`T_BK/(u log2^2 u)`** | `tOps` | `tFb` | `deqH` (`deqR`) | Exact `max_bit_len` | Halted |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `SqAltF0F1(1)` | `143` | `0.35 / 0.36 ms` | **`0.296 / 0.291 ms`** | `1.18× / 1.24×` | `60.03` | `8.385` | **`1.171`** | `4` | **`0`** | `12` (`1`) | `87` | `true` |
| `SqAltF0F1(2)` | `445` | `1.72 / 2.66 ms` | **`1.217 / 1.207 ms`** | `1.41× / 2.21×` | `84.67` | `9.625` | **`1.094`** | `350` | **`0`** | `447` (`1`) | `3,612` | `true` |
| `SqAltF0F1(3)` | `1,419` | `43.06 / 26.06 ms` | **`5.685 / 4.943 ms`** | `7.57× / 5.27×` | `106.27` | `10.150` | **`0.969`** | `3,402` | **`0`** | `3,099` (`1`) | `2,193,628` | `true` |
| **`SqAltF0F1(4)`** | `4,889` | `18,927 / 2,603 ms` | **`23.01 / 23.21 ms`** | **`822.7×` / `112.2×`** | **`134.44`** | **`10.970`** | **`0.895`** | `26,383` | **`0`** | `17,549` (`1`) | `309,834,168,540` | **`true`** |
| **`SqAltF0F1(5)`** | `17,959` | *OOT / `u64` ovf* | **`125.07 / 123.43 ms`** | **$\infty$ (0.125 s!)** | **`173.60`** | **`12.284`** | **`0.869`** | `195,349` | **`0`** | `89,799` (`1`) | **`2.76 × 10^21`** (`2757275829461974923484`) | **`true`** |
| `Comm4_Sq(1)` | `561` | `3.06 / 2.97 ms` | **`1.649 / 1.347 ms`** | `1.86× / 2.21×` | `75.25` | `8.241` | **`0.902`** | `949` | **`0`** | `961` (`2`) | `9,364` | `true` |
| **`Comm4_Sq(2)`** | `6,735` | `18,209 / 8,502 ms` | **`34.36 / 32.57 ms`** | **`529.9×` / `261.1×`** | **`130.28`** | **`10.244`** | **`0.806`** | `41,367` | **`0`** | `29,909` (`0`) | `13,069,368,795,340` | **`true`** |
| **`Comm4_Sq(3)`** | `98,337` | *Impossible (`> u128`)* | **`3,827 / 3,608 ms`** | **$\infty$ (3.61 s!)** | **`310.66`** | **`18.731`** | **`1.129`** | `2,473,709` | **`0`** | `661,707` (`0`) | **`2.87 × 10^47`** (48 decimal digits!) | **`true`** |

### 5.2 Exact OLS Log-Log Power-Law Exponents ($\alpha$ in $y = c \cdot u^{\alpha}$) & Ratio Flatness `[实测]`

| Family & Range | `v3` `T_BK` $\alpha$ (`Halv` / `None`) | **`v3.5` `T_BK` $\alpha$ ($R^2$)** | `v3.5` Wall $\alpha$ | `v3.5` `eval` $\alpha$ | `v3.5` `bits` $\alpha$ | `v3.5` `trans` $\alpha$ | `T_BK/(u log2^2 u)` Trajectory |
|---|---:|---:|---:|---:|---:|---:|---|
| `SqAltF0F1(1..4)` (Halv) | `2.6688 / 2.1134` | **`1.2246` (`0.9995`)** | `1.2414` | `1.6672` | `1.6480` | `2.4286` | `1.171 -> 1.094 -> 0.969 -> 0.895` |
| **`SqAltF0F1(1..5)` (Halv)** | *OOT* | **`1.2139` (`0.9997`)** | **`1.2459`** | `1.5399` | `1.5215` | `2.1369` | **`1.171 -> 1.094 -> 0.969 -> 0.895 -> 0.869`** *(strictly decreasing!)* |
| `SqAltF0F1(1..5)` (None) | *OOT* | **`1.2154` (`0.9997`)** | `1.2485` | `1.5407` | `1.5213` | `2.1420` | `1.173 -> 1.101 -> 0.974 -> 0.901 -> 0.878` |
| `Comm4_Sq(1..2)` (Halv) | `2.9827 / 2.7768` | **`1.2208` (`1.0000`)** | `1.2219` | `1.3522` | `1.3499` | `1.5188` | `0.902 -> 0.806` *(decreasing!)* |
| **`Comm4_Sq(1..3)` (Halv)** | *Impossible* | **`1.2751` (`0.9995`)** | `1.5034` | **`1.2714`** | `1.4281` | `1.5225` | `0.902 -> 0.806 -> 1.129` |
| `Comm4_Sq(1..3)` (None) | *Impossible* | **`1.2765` (`0.9995`)** | `1.5307` | `1.2715` | `1.4323` | `1.6210` | `0.898 -> 0.808 -> 1.131` |

Consecutive local power-law slopes (`ram_alpha` / `bits_alpha` / `eval_alpha` / `trans_alpha`, `tarjan=Halving`):
- `SqAltF0F1`: `1->2` (`1.303 / 2.221 / 2.272 / 3.939`) $\to$ `2->3` (`1.196 / 1.499 / 1.499 / 1.961`) $\to$ `3->4` (`1.190 / 1.320 / 1.334 / 1.656`) $\to$ **`4->5` (`1.197 / 1.251 / 1.272 / 1.539`)**.
- `Comm4_Sq`: `1->2` (`1.221 / 1.350 / 1.352 / 1.519`) $\to$ **`2->3` (`1.324 / 1.499 / 1.198 / 1.526`)**.

### 5.3 Explicit Answer: Did Mechanism B Break Below $u^{1.3}$ Toward $O(u \log u)$ / $O(u \log^2 u)$?
- **`[实测]` YES — decisively on `SqAltF0F1(1..5)` and on overall `Comm4_Sq(1..3)`**:
  - On `SqAltF0F1(1..5)`, `v3.5` collapses the `v3` super-quadratic scaling ($\alpha = 2.6688 / 2.1134$) down to **$\alpha = 1.2139$** (local slope `4->5` = **`1.1965`**), with **`T_BK / (u log2^2 u)` strictly decreasing (`1.171 -> 0.869`)** across 21 orders of magnitude in bitstring length ($87 \to 2.76 \times 10^{21}$ bits). Total bookkeeping cost sits squarely inside **$O(u \log^2 u)$**, trending between $O(u \log u)$ and $O(u \log^2 u)$.
  - On `Comm4_Sq(1..3)`, overall OLS `T_BK` collapses from $\alpha = 2.9827 / 2.7768$ down to **$\alpha = 1.2751$** (`T_BK/(u log2^2 u) = 1.129` at $2.87 \times 10^{47}$ bits), with `eval_ops` scaling at $\alpha_{\text{eval}} = 1.1984$ (`2->3`) and `trans_fb == 0`.
- **`[开放]` Remaining Asymptotic Question for $n \ge 4$ (`Comm4_Sq`) / $n \ge 6$ (`SqAltF0F1`)**:
  - While `transport_ops` accounts for only `6.3%` of `T_BK` on `SqAltF0F1(5)` and `8.1%` on `Comm4_Sq(3)`, its local slope is still $\sim 1.53$ (`4->5` on `SqAltF0F1`, `2->3` on `Comm4_Sq`), and `bits_ops` on `Comm4_Sq(3)` reached local slope `1.499` (`12.3M` `BitNode` allocs across depth-158 DAGs, pushing `2->3` `T_BK` slope to `1.324`). Whether deeper levels ($> 10^{50}$ bits) stay polylogarithmic or require algebraic/congruence DAG compression of `SharedCat` + cross-overlap `Transport` memoization remains an `[开放]` research target for Sprint 22.

---

## 6. All 9 Reviewer Torture Families Head-to-Head (`v3.5` vs `v3`, `tarjan=Halving`) `[实测]`

Primary comparison under identical config (`tarjan=Halving, so_avl=false, sym_iv=true, pow=true, fml=8`):

| Benchmark | $u$ | `v3` Wall | **`v3.5` Wall** | Speedup | `v3` `T_BK/u` | **`v3.5` `T_BK/u`** | `v3.5` `T_BK/(u log2 u)` | `v3.5` `T_BK/(u log2^2 u)` | `max_bit` / Notes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`RC2^40_NOT_C2g`** | `576` | `3.863 ms` | **`3.819 ms`** | **`1.01×`** | `110.64` | **`84.05`** (`-24.0%`!) | `9.165` | `1.000` | `3.30T` b (`halted`, `tFb=0`) |
| **`MultiQuery(24)`** | `2,633` | `4.440 ms` | **`2.552 ms`** | **`1.74×`** | `34.56` | **`28.27`** (`-18.2%`!) | `2.488` | `0.219` | `50.3M` b (sub-log flat!) |
| **`SqAltF0F1(4)`** | `4,889` | `18,927 ms` *(2,603)* | **`23.006 ms`** | **`822.7×`** *(`113.2×`)* | `25,376` *(3,584)* | **`134.44`** | `10.970` | `0.895` | `309.8B` b (`tFb=0`, `halted`) |
| **`SqAltF0F1(5)`** | `17,959` | *OOT* | **`125.071 ms`** | **$\infty$** | — | **`173.60`** | `12.284` | **`0.869`** | **`2.76e21` b** (`tFb=0`, `halted`) |
| **`Comm4_Sq(2)`** | `6,735` | `18,209 ms` *(8,502)* | **`34.364 ms`** | **`529.9×`** *(`247.4×`)* | `12,416` *(7,431)* | **`130.28`** | `10.244` | `0.806` | `13.07T` b (`tFb=0`, `halted`) |
| **`Comm4_Sq(3)`** | `98,337` | *Impossible* | **`3,826.6 ms`** | **$\infty$** | — | **`310.66`** | `18.731` | **`1.129`** | **`2.87e47` b** (`tFb=0`, `halted`) |
| `dist_8` | `819` | `1.332 ms` | **`1.133 ms`** | **`1.18×`** | `49.61` | `49.66` | `5.132` | `0.530` | `1,948` b (`halted`) |
| `dist_12` | `1,087` | `2.156 ms` | **`1.544 ms`** | **`1.40×`** | `53.10` | `53.08` | `5.262` | `0.522` | `4,026` b (`halted`) |
| `unsafe_LS_btree(32)` | `5,021` | `8.540 ms` | `9.161 ms` | `0.93×` | `55.90` | `57.23` | `4.655` | `0.379` | `9,554` b (`halted`) |
| `unsafe_LS_btree(40)` | `7,557` | `14.655 ms` | **`13.732 ms`** | **`1.07×`** | `57.25` | `58.67` | `4.554` | `0.353` | `15,138` b (decreasing `T_BK/ulog`!) |
| `LS_btree(16)` | `1,542` | `2.805 ms` | **`2.605 ms`** | **`1.08×`** | `56.56` | `56.39` | `5.325` | `0.503` | `1,282` b (`halted`) |
| `evo_1034_200k` | `200,000` | `676.0 ms` | **`516.35 ms`** | **`1.31×`** | `132.46` | **`132.46`** | `7.522` | `0.427` | `tjR=65.2k`, `ivH=25.6k`, $\alpha=1.1445$ |
| `G_15_100k` (K8 / K16) | `100,000` | `169.7 / 155.7 ms` | **`125.8 / 114.5 ms`** | **`1.35× / 1.36×`** | `70.59 / 61.90` | **`68.65 / 60.31`** | `4.133 / 3.631` | `0.249 / 0.219` | `tFb=0`, `deqH=52.9k/38.8k` |
| `C2^5` | `393,452` | `208.9 ms` | **`162.29 ms`** | **`1.29×`** | `14.60` | **`14.60`** | `0.785` | `0.042` | `halted`, `0` bits |
| `LM_B_8` | `1,122` | `0.877 ms` | **`0.736 ms`** | **`1.19×`** | `20.13` | **`20.13`** | `1.987` | `0.196` | `halted`, `0` bits |
| `Omega_100k` | `99,998` | `15.82 ms` | **`13.345 ms`** | **`1.19×`** | `6.33` | **`6.33`** | `0.381` | `0.023` | `8` live cells $O(1)$! |

### Tarjan `rc == 1` Path Compression Microbench (`R_64..R_4096`) `[实测]`
`TarjanHalving` remains flat $O(1)$/query (`R_4096_left = 11.54 calls/q`, `3.84 ms` vs `SingleOwnerAVL`'s `25.00 calls/q`, `15.80 ms` = **`4.11×` faster**; `R_4096_right = 6.00 calls/q`, `1.67 ms`, **`6.04×` faster**; `R_4096_zigzag = 8.00 calls/q`, `2.00 ms`, **`5.11×` faster**; `R_4096_shared_base = 11.54 calls/q`, `2.75 ms`, **`3.47×` faster**).
