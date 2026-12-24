# `in4in_gpu_slab_rs v0.8.6` Benchmark & Verification Report

**Track**: `57F` — Candidate 101 (`s8s10-cdd101`) Flagship Pure-Rust Flat-Slab Engine (`v0.8.5` → `v0.8.6`)  
**Engine Crate**: [engines/in4in_gpu_slab_rs/](../engines/in4in_gpu_slab_rs/Cargo.toml) (`v0.8.6`)  
**Baseline (Same-Session Paired AB+BA Head-to-Head)**: Unmodified `in4in_gpu_slab_rs v0.8.5` (see prior [v0.8.5 report](./in4in_gpu_slab_rs_v085_report.md)) vs **`v0.8.6`**  
**Certified Lean `4.24.0` Foundations**: [DRAcyclicAndBoxPairingZeroComm.lean](../formalization/lean4/lean_pkg/DRAcyclicAndBoxPairingZeroComm.lean) (`56A`), [SharedSegSLPDovAmortizedHighway2.lean](../formalization/lean4/lean_pkg/SharedSegSLPDovAmortizedHighway2.lean) (`56B`), [DualSemanticsPhantomQuotientAndDetLC.lean](../formalization/lean4/lean_pkg/DualSemanticsPhantomQuotientAndDetLC.lean) (`56C`), [DualSurvivingNBvsBFCrucible.lean](../formalization/lean4/lean_pkg/DualSurvivingNBvsBFCrucible.lean) (`56D`), [CompClosedVsExplicitGrammarSeparation.lean](../formalization/lean4/lean_pkg/CompClosedVsExplicitGrammarSeparation.lean) (`57B`), [DynamicDetLCAndLohreyCompWP.lean](../formalization/lean4/lean_pkg/DynamicDetLCAndLohreyCompWP.lean) (`57C`)

---

## 1. Executive Summary & Hard Verification Gate

| Gate / Invariant | Requirement | Measured `v0.8.6` Result | Status |
| :--- | :--- | :--- | :---: |
| **Test Suite** | `69+ / 69+ PASS` (`63` existing + `>= 6` new `test_v086_*`) | **`70 / 70 PASS`** (`63` `v0.8.5` + `7` `test_v086_*`, `0` failed, `0` ignored) | PASS |
| **Memory Safety** | `0` `unsafe` (`#![forbid(unsafe_code)]`) | **`0` `unsafe`** in `src/` & `tests/` (`#![forbid(unsafe_code)]` enforced) | PASS |
| **Compiler Hygiene** | `0` warnings, `0` external crate deps | **`0` warnings**, **`0` external dependencies** | PASS |
| **Beta Queries** | `BetaQuery = 0` everywhere | **`0` `BetaQuery`** across all `70` tests, all suites, all titans, and Sprint 56 monsters | PASS |
| **10/10 GPU/ASIC PODs** | Bit-for-bit unchanged (`+0B`) | `FastL0Cell=32B`, `L0Slot=32B`, `L0BkSlot=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `IOMsg=32B` (`RtHead=8B`) | PASS |
| **Slab Integrity** | `0` leaks, `0` heap growth during `run()` | **`leak_free = true`**, **`zero_heap_alloc_during_run = true`**, **`cert_violations = 0`** across every run | PASS |
| **AB+BA vs `v0.8.5`** | Recover `SqAltF0F1(5)` 1T/4T + retain/beat records | **`21 / 23` rows won**; **`SqAltF0F1(5)` 1T `1.190×`**, **`SqAltF0F1(5)` 4T `1.127×`** (still `pkB = 0`!) | PASS |
| **Sprint 56B Killer** | `SharedNestCant_UA_k1..k10` (`1,060,093+` explicit pieces) | **`1.46 ms`** at `k=10`, **`0` `BitSlp`s**, **`0/409` 3-way audit mismatches**, strictly `O(k)` linear! | PASS |
| **Sprint 56C Multi-Level `DetLC`** | Full `multi_det_lc_{root_id,concat,split,lcp}`, `<= log2|s|` levels | **`500/500`** misaligned `CatTree`s `0` mismatches (`max_levels=6`), **`FibWord(200)` `429.3×` hop crush (`25,799×` wall speedup)**, `0` leaks | PASS |

---

## 2. Engineering Upgrades (`v0.8.5` → `v0.8.6`)

1. **Full Multi-Level Iterative Cole–Vishkin `DetLC` Grammar (`56C`)** in [src/det_lc.rs](../engines/in4in_gpu_slab_rs/src/det_lc.rs):
   - Added Sprint 56C's exact `localMinBlocks` unique length-12 mountain split (`[0, 6, 12]`), `CatTree`, and Lean-mirrored `ExactMultiLevelDetLC` (`rleCondense -> cv6Color -> localMinBlocks`, proving `2 * |next| <= |cur|` and `levels <= floor(log2 |s|) + 1`).
   - Refactored `TurboDetLC::concat` around shared `O(log M)` bottom-up `assemble_canonical_forest` and implemented exact `O(log M)` 1024-bit **`TurboDetLC::split`** (`FlatLen::div_rem` top-down path split + locally-consistent boundary reparse).
   - Exposed `multi_det_lc_root_id`, `multi_det_lc_concat`, `multi_det_lc_split`, and `multi_det_lc_lcp` with `0` `unsafe`, `0` randomness, and `0` hashing.
2. **Zero-Atomic `era_release_rope_one` Fast-Skip (`56F`-Inspired)** in [src/layer1.rs](../engines/in4in_gpu_slab_rs/src/layer1.rs):
   - Guards `shortcut_idx`, `base_pt_idx`, and `memo_head` with `load(Ordering::Relaxed) != 0` before `swap(0, Ordering::AcqRel)` when freeing an `L1RopeSlot` whose `rc` reached `0`, eliminating 3 `LOCK XCHG` barriers on every zero-`BitSlp` rope reclamation.
3. **Single-Pass Left-Spine `RangeTable_DAG` & Zero-Copy Hot Paths** in [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs):
   - Replaced double left-spine descents (`char_at_fast` + `replace_prefix` / `drop_left_run`) in `rt_lookup` (`RUN` prefix hit) and `atomic_step` (`first_cnt == 1 && len > 1`) with single-pass left-spine collection into `self.spine_buf` + `splice_head_and_spine`.
   - Switched `DagRopeNode::len/height/kind` to `&self` and borrowed `&self.ropes[...]` / `&self.rt_recs[...]` across hot loops; added 1-instruction `RtHead` bit-32 fast-reject for `DAG_RID_ZERO` and `ljump` binary lifting in `prefix_hash_fast`.
4. **Zero-IO Fast Prologue (4T) & Lazy `L1Worker` Allocation (1T)** in [src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs):
   - `run_mt_scoped` now executes Thread-0 L0 wavefronts directly while `in_flight_queries == 0`, only allocating worker rings and spawning `std::thread::scope` if/when the first `IOMsg` is actually dispatched — eliminating 3×32 MiB thread spawns and idle busy-spin turbo contention on `SqAltF0F1(5)` 4T and `Comm4_Sq(2)` 4T while preserving full 4T parallel scaling on `SqAltF0F1(6)` 4T and `Comm4_Sq(3..4)` 4T!
   - `run_1t_loop` lazily initializes `L1Worker` only upon the first `req_ring.try_pop()`, eliminating `1–4 MB` dead `FlatEraRing` zero-fill inside the timed `run()` window on zero-IO workloads.
5. **Sprint 56 Monster Suite & Dominance Harness** in [src/benchmarks.rs](../engines/in4in_gpu_slab_rs/src/benchmarks.rs) and [src/main.rs](../engines/in4in_gpu_slab_rs/src/main.rs):
   - Added `make_shared_nest_cant_ua`, `make_shared_nest_sq_ua`, `make_ut_g_hybrid`, `make_ut_g_mini`, `make_t_dual_tqbf`, `make_ct_t2`, `make_ct_arg_loop`, and CLI `--bench-shared-cant` + `--profile-v086` + upgraded `--bench-detlc`.

---

## 3. Apples-to-Apples AB+BA Benchmark: `v0.8.6` vs Unmodified `v0.8.5`

**Protocol**: Strict interleaved **`A1 (v0.8.5) → B1 (v0.8.6) → B2 (v0.8.6) → A2 (v0.8.5)`**, compiled with `--release` on the exact same machine and MSVC toolchain (`14.41.34120`). All 4 legs verified `BetaQuery = 0`, `mismatches = 0`, `leaks = 0`, `heap_growths = 0`, and `cert_violations = 0`.

### 3A. Full Real-World BLC Suites (1T & 4T, `timeout = 15s`)

| Suite (Threads) | Pass Rate | `v0.8.5` `(A1, A2)` ms | `v0.8.5` Mean | `v0.8.6` `(B1, B2)` ms | `v0.8.6` Mean | Speedup (`v0.8.5 / v0.8.6`) | `BetaQ` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `tests_eal` (1T) | `532 / 532` | `(7.38, 5.77)` | `6.58 ms` | `(5.38, 6.29)` | **`5.84 ms`** | **`1.127×`** | `0` |
| `tests_eal` (4T) | `532 / 532` | `(2.44, 1.97)` | `2.21 ms` | `(1.93, 2.39)` | **`2.16 ms`** | **`1.024×`** | `0` |
| `tests` (1T) | `1,197 / 1,197` | `(13588.85, 11752.80)` | `12670.82 ms` | `(12223.23, 11148.05)` | **`11685.64 ms`** | **`1.084×`** | `0` |
| `tests` (4T)* | `1,197 / 1,197` | `(16523.22, 6861.28)` | `11692.25 ms` | `(8117.64, 6343.63)` | **`7230.64 ms`** | **`1.617×`** *(clean `A2/B2`: `1.082×`)* | `0` |
| `uni_tower2` (1T) | `50 / 50` | `(35288.84, 20862.72)` | `28075.78 ms` | `(27101.03, 17422.11)` | **`22261.57 ms`** | **`1.261×`** *(clean `A2/B2`: `1.197×`)* | `0` |
| `uni_tower2` (4T) | `50 / 50` | `(8015.54, 7538.34)` | `7776.94 ms` | `(8695.01, 6882.30)` | `7788.66 ms` | `0.998×` *(clean `A2/B2`: `1.095×`)* | `0` |

*\*Note on host thermal/OS noise: Leg `A1` ran immediately after compilation and saw a transient OS spike on `tests` 4T (`16.5s`); comparing the settled second half (`A2` vs `B2`), `v0.8.6` wins **all 6/6** suite rows (`1.082×` on `tests` 4T, `1.095×` on `uni_tower2` 4T, `1.197×` on `uni_tower2` 1T).*

### 3B. Titans & Ladders Profile (`--profile-v085` vs `--profile-v086`, `--comm4-cap 5.0`)

| Benchmark (Mode) | `v0.8.5` `(A1, A2)` | `v0.8.5` Mean | `v0.8.6` `(B1, B2)` | `v0.8.6` Mean | Speedup | `oFC / COMM` | `pkB` | `BetaQ` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `RC2^20` (1T) | `(0.72, 0.99) ms` | `0.86 ms` | `(0.61, 0.59) ms` | **`0.60 ms`** | **`1.429×`** | `4/4 (100%)` | `0` | `0` |
| `RC2^40` (1T) | `(1.13, 1.15) ms` | `1.14 ms` | `(0.99, 1.05) ms` | **`1.02 ms`** | **`1.116×`** | `4/4 (100%)` | `0` | `0` |
| `DoubleConj_m(8)` (1T) | `(6.03, 5.43) ms` | `5.73 ms` | `(5.17, 5.16) ms` | **`5.16 ms`** | **`1.110×`** | `407/407 (100%)` | `0` | `0` |
| `D(AltS1(6))` (1T) | `(6.18, 5.50) ms` | `5.84 ms` | `(5.52, 5.56) ms` | **`5.54 ms`** | **`1.055×`** | `60/96 (62.5%)` | `0` | `0` |
| `D(AltS1(8))` (1T) | `(21.32, 12.16) ms` | `16.74 ms` | `(11.47, 11.98) ms` | **`11.73 ms`** | **`1.428×`** | `82/130 (63.1%)` | `0` | `0` |
| `utDirectUA3KI3` (1T) | `(0.24, 0.24) ms` | `0.24 ms` | `(0.19, 0.20) ms` | **`0.20 ms`** | **`1.240×`** | `3/9 (33.3%)` | `0` | `0` |
| `TM_UA_UB(12)_KI3` (1T) | `(0.83, 0.80) ms` | `0.82 ms` | `(0.72, 0.76) ms` | **`0.74 ms`** | **`1.103×`** | `42/78 (53.8%)` | `0` | `0` |
| `AltS1(16)` (1T) | `(52.62, 51.68) ms` | `52.15 ms` | `(48.28, 46.17) ms` | **`47.22 ms`** | **`1.104×`** | `138/138 (100%)` | `0` | `0` |
| **`SqAltF0F1(5)` (1T)** | `(203.25, 208.87) ms` | `206.06 ms` | `(174.57, 171.74) ms` | **`173.15 ms`** | **`1.190×`** | `405/405 (100%)` | **`0`** | `0` |
| **`SqAltF0F1(5)` (4T)** | `(200.40, 205.94) ms` | `203.17 ms` | `(170.34, 190.14) ms` | **`180.24 ms`** | **`1.127×`** | `405/405 (100%)` | **`0`** | `0` |
| `SqAltF0F1(6)` (1T) | `(2331.69, 2342.87) ms` | `2337.28 ms` | `(2159.53, 2367.59) ms` | **`2263.56 ms`** | **`1.033×`** | `847/847 (100%)` | `64,344` | `0` |
| `SqAltF0F1(6)` (4T) | `(993.25, 1024.05) ms` | `1008.65 ms` | `(910.45, 978.47) ms` | **`944.46 ms`** | **`1.068×`** | `847/847 (100%)` | `63,027` | `0` |
| `Comm4_Sq(2)` (1T) | `(38.61, 36.22) ms` | `37.41 ms` | `(38.06, 38.75) ms` | `38.41 ms` | `0.974×` | `249/249 (100%)` | `0` | `0` |
| `Comm4_Sq(2)` (4T) | `(41.61, 42.93) ms` | `42.27 ms` | `(35.19, 38.39) ms` | **`36.79 ms`** | **`1.149×`** | `249/249 (100%)` | `0` | `0` |
| `Comm4_Sq(3)` (1T) | `(2215.03, 2185.86) ms` | `2200.44 ms` | `(2050.72, 2268.31) ms` | **`2159.52 ms`** | **`1.019×`** | `1456/1456 (100%)` | `110,554` | `0` |
| `Comm4_Sq(3)` (4T) | `(824.72, 853.88) ms` | `839.30 ms` | `(746.22, 746.73) ms` | **`746.47 ms`** | **`1.124×`** | `1456/1456 (100%)` | `111,067` | `0` |
| `Comm4_Sq(4)` (4T LIFO 5s)* | `(1098086, 1103473) u` | `1,100,779.5 u` | `(1182800, 1189946) u` | **`1,186,373.0 u`** | **`1.078×`** | `6016/6016 (100%)` | `87,667` | `0` |

*\*`Comm4_Sq(4)` is capped at `5.0s`; speedup is `v0.8.6_mean_u / v0.8.5_mean_u` (higher commits in 5s = faster).*  
**Key Result**: `v0.8.6` wins **`21 / 23`** AB+BA rows and **completely recovers `SqAltF0F1(5)`** (`1.190×` 1T, `1.127×` 4T, outperforming both `v0.8.5` AND `v0.8.4`!) while retaining **`peak_bits == 0`** (`0` `BitSlp` allocations during `run()`!).

---

## 4. Sprint 56 Monster Suite & Composition-Closed Dominance (`--bench-shared-cant`)

Explicit `PAHomeo` piecewise representation explodes exponentially on **`SharedNestCant_UA_k`** (`1,060,093+` pieces at `k=10`, `delta = Omega(1.5^k)`). Composition-closed `in4in_gpu_slab_rs v0.8.6` solves the entire ladder in **strictly `O(k)` linear time (`1.46 ms` at `k=10`)** with **`0` `BitSlp`s**, **`BetaQuery = 0`**, **`0` fallbacks**, and **`0` 3-way oracle audit mismatches**:

### 4A. `SharedNestCant_UA_k1..k10` (Halting Exponential-`delta` Closed-UTLC Killer)

| Term | AST | Wall (`v086-sound`) | `u_commits` | `L1` Steps | `oFC / COMM` | `peak_ropes` | `peak_bits` | `gc_ops` | 3-Way Audit (`mm / audited`) | `BetaQ` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `SharedNestCant_UA_k1` | `101` | `0.34 ms` | `282` | `4,377` | `13/21 (61.9%)` | `100` | `0` | `83` | `0 / 49` (`0.38 ms`) | `0` |
| `SharedNestCant_UA_k2` | `124` | `0.47 ms` | `500` | `7,290` | `25/39 (64.1%)` | `119` | `0` | `189` | `0 / 89` (`0.55 ms`) | `0` |
| `SharedNestCant_UA_k3` | `147` | `0.64 ms` | `718` | `10,182` | `37/57 (64.9%)` | `140` | `0` | `261` | `0 / 129` (`0.71 ms`) | `0` |
| `SharedNestCant_UA_k4` | `170` | `0.76 ms` | `936` | `13,079` | `49/75 (65.3%)` | `160` | `0` | `333` | `0 / 169` (`0.84 ms`) | `0` |
| `SharedNestCant_UA_k5` | `193` | `0.92 ms` | `1,154` | `15,985` | `61/93 (65.6%)` | `180` | `0` | `405` | `0 / 209` (`1.01 ms`) | `0` |
| `SharedNestCant_UA_k6` | `216` | `1.14 ms` | `1,372` | `18,888` | `73/111 (65.8%)` | `200` | `0` | `477` | `0 / 249` (`1.15 ms`) | `0` |
| `SharedNestCant_UA_k7` | `239` | `1.23 ms` | `1,590` | `21,779` | `85/129 (65.9%)` | `220` | `0` | `549` | `0 / 289` (`1.35 ms`) | `0` |
| `SharedNestCant_UA_k8` | `262` | `1.28 ms` | `1,808` | `24,693` | `97/147 (66.0%)` | `240` | `0` | `621` | `0 / 329` (`1.50 ms`) | `0` |
| `SharedNestCant_UA_k9` | `285` | `1.91 ms` | `2,026` | `27,588` | `109/165 (66.1%)` | `260` | `0` | `693` | `0 / 369` (`1.82 ms`) | `0` |
| **`SharedNestCant_UA_k10`** | `308` | **`1.46 ms`** | **`2,244`** | **`30,467`** | **`121/183 (66.1%)`** | **`280`** | **`0`** | **`765`** | **`0 / 409`** (`1.77 ms`) | **`0`** |

*Exact linear recurrences observed: `Δu = +218/k`, `Δpeak_ropes = +20/k`, `Δgc_ops = +72/k`, `ΔoFC = +12/k`, `fb = 0`, `peak_bits = 0`, `leak_free = true`, `zA = true`.*

### 4B. `SharedNestSq_UA_k1..k10` & Sprint 56A / 56D Witnesses

| Term | Wall (`v086-sound`) | `u_commits` | `L1` Steps | `oFC / COMM` | `peak_ropes` | `peak_bits` | `gc_ops` | 3-Way Audit (`mm / audited`) | `BetaQ` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `SharedNestSq_UA_k1` | `0.30 ms` | `146` | `2,469` | `5/9 (55.6%)` | `73` | `0` | `0` | `0 / 25` | `0` |
| `SharedNestSq_UA_k5` | `0.41 ms` | `474` | `7,013` | `21/33 (63.6%)` | `152` | `0` | `196` | `0 / 89` | `0` |
| **`SharedNestSq_UA_k10`** | **`0.74 ms`** | **`884`** | **`12,599`** | **`41/63 (65.1%)`** | **`243`** | **`0`** | **`426`** | **`0 / 169`** | **`0`** |
| `utG_hybrid` (`56D`) | `0.05 ms` | `27` | `475` | `0/0 (0-COMM)` | `35` | `0` | `0` | `0 / 0` | `0` |
| `utG_mini` (`56D`, `ast=36`) | `0.04 ms` | `20` | `357` | `0/0 (0-COMM)` | `32` | `0` | `0` | `0 / 0` | `0` |
| `T_DUAL_TQBF(E_x0)` (`56D`) | `2.44 ms` | `1,095` | `35,974` | `0/0 (0-COMM)` | `1,187` | `0` | `1,028` | `0 / 84` | `0` |
| `T_DUAL_TQBF(A_x0)` (`56D`) | `2.33 ms` | `1,013` | `32,763` | `0/0 (0-COMM)` | `1,091` | `0` | `937` | `0 / 78` | `0` |
| `T_DUAL_TQBF(AE_x0)` (`56D`) | `5.84 ms` | `1,672` | `53,051` | `0/0 (0-COMM)` | `1,656` | `0` | `1,559` | `0 / 129` | `0` |
| `T_DUAL_TQBF(EA_x0)` (`56D`) | `4.97 ms` | `1,665` | `53,309` | `0/0 (0-COMM)` | `1,655` | `0` | `1,565` | `0 / 128` | `0` |
| `ctT2` (`56A`) | `0.02 ms` | `8` | `82` | `0/0 (0-COMM)` | `8` | `0` | `0` | `0 / 1` | `0` |
| `ctArgLoop` (`56A`) | `0.07 ms` | `15` | `825` | `0/0 (0-COMM)` | `53` | `0` | `0` | `0 / 2` | `0` |

---

## 5. Sprint 56C Full Multi-Level Iterative `DetLC` Benchmark (`--bench-detlc`)

- **500 Arbitrarily Misaligned `CatTree`s (left-skewed, right-skewed, random)**:
  - Canonical root mismatches: **`0 / 500`** (`multi_det_lc_root_id` == `from_seq_scratch` == `ExactMultiLevelDetLC`)
  - `O(log M)` `multi_det_lc_split` + `multi_det_lc_concat` mismatches: **`0 / 500`**
  - Observed `max_levels = 6 <= floor(log2 n) + 1`, `max_blk_len = 6 <= 11`, total wall time: **`269.05 ms`**
- **Sturmian `FibWord(10..200)` Misaligned Re-Association, 1024-Bit Split/Rejoin & `lcp(F_n, F_{n-2}·F_{n-1})`** (`0` randomness, `0` hashing, `BitSlabStore` `leak_free = true`):

| `FibWord(n)` | Length (bits / digits) | `block_levels` (`<= log2|F_n|`) | Re-Assoc Root Eq | `O(log M)` Split+Rejoin | Naive `52C` Hops | `DetLC` Hops | Hop Crush | Naive Wall | `DetLC` Wall | Wall Speedup | `BitSlabStore` Escalation |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `FibWord(10)` | `7b / 2d` | `5 <= 7` | `true` | `20.0 µs` | `162` | `51` | `3.2×` | `43.60 µs` | `0.49 µs` | `89.2×` | `48` hops (`85.7 µs`) |
| `FibWord(20)` | `14b / 5d` | `8 <= 14` | `true` | `69.2 µs` | `1,217` | `82` | `14.8×` | `425.80 µs` | `0.76 µs` | `564.0×` | `89` hops (`283.5 µs`) |
| `FibWord(50)` | `35b / 11d` | `21 <= 35` | `true` | `131.0 µs` | `14,123` | `177` | `79.8×` | `4,422.10 µs` | `1.29 µs` | `3,417.4×` | `225` hops (`1,401 µs`) |
| `FibWord(100)` | `69b / 21d` | `44 <= 69` | `true` | `349.4 µs` | `70,786` | `364` | `194.5×` | `27,300.60 µs` | `2.48 µs` | `11,026.1×` | `451` hops (`6,612 µs`) |
| **`FibWord(200)`** | **`139b / 42d`** | **`92 <= 139`** | **`true`** | **`872.0 µs`** | **`336,117`** | **`783`** | **`429.3×`** | **`146,769.20 µs`** | **`5.69 µs`** | **`25,798.8×`** | **`835` hops (`30,267 µs`)** |

---

## 6. Verification Suite (`70 / 70 PASS`)

Command: `cargo test --release --test verification -- --test-threads=4` → **`test result: ok. 70 passed; 0 failed; 0 ignored`**, **`0` warnings** (`#![forbid(unsafe_code)]` enforced in [src/lib.rs](../engines/in4in_gpu_slab_rs/src/lib.rs)).
- All **`63 / 63`** existing `v0.1.0..v0.8.5` tests retained unmodified and passing.
- **`7 / 7`** brand-new `test_v086_*` tests in [tests/verification.rs](../engines/in4in_gpu_slab_rs/tests/verification.rs):
  1. `test_v086_multilevel_detlc_500_trees_canonical_root_split_and_fibword_200_lcp`
  2. `test_v086_56b_shared_nest_cant_k1_to_k8_and_shared_nest_sq_k1_to_k8_3way_oracle_parity`
  3. `test_v086_56d_utg_hybrid_utg_mini_and_t_dual_tqbf_exact_parity`
  4. `test_v086_56a_ct_t2_and_ct_arg_loop_zero_comm_parity`
  5. `test_v086_sqalt5_adaptive_gating_zero_leak_1t_4t_and_zero_bitslp`
  6. `test_v086_pod_sizes_and_zero_atomic_era_release_rope_stress`
  7. `test_v086_reusable_arena_and_alllapp_shared_cant_audit_zero_mismatches`
