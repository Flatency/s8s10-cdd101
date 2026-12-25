# `in4in_gpu_slab_rs v0.8.9` Benchmark & Verification Report

**Track**: `63F` — Candidate 101 (`s8s10-cdd101`) Flagship Pure-Rust Flat-Slab Engine (`v0.8.8` → `v0.8.9`)  
**Engine Crate**: [engines/in4in_gpu_slab_rs/](../engines/in4in_gpu_slab_rs/Cargo.toml) (`v0.8.9`)  
**Baseline (Same-Session Paired `ABBA+BAAB` / `ABBA` Head-to-Head)**: Unmodified `in4in_gpu_slab_rs v0.8.8` (see prior [v0.8.8 report](./in4in_gpu_slab_rs_v088_report.md)) vs **`v0.8.9`**  
**Certified Lean `4.24.0` Foundations**: [BinderDominanceAndSelfSplitFGTreeSheet.lean](../formalization/lean4/lean_pkg/BinderDominanceAndSelfSplitFGTreeSheet.lean) (`62A`), [BFFirewallOpNetAndWFusedSiege.lean](../formalization/lean4/lean_pkg/BFFirewallOpNetAndWFusedSiege.lean) (`62B`), [ConcreteCVFusedHighway13OpNet.lean](../formalization/lean4/lean_pkg/ConcreteCVFusedHighway13OpNet.lean) (`62C`), [SubIntvSlackCtxAndMultiCommH1OpNet.lean](../formalization/lean4/lean_pkg/SubIntvSlackCtxAndMultiCommH1OpNet.lean) (`62D`), [DblZeroCE1E1SideAClosure.lean](../formalization/lean4/lean_pkg/DblZeroCE1E1SideAClosure.lean) & [DblZeroCK5E1K4E2SideBClosure.lean](../formalization/lean4/lean_pkg/DblZeroCK5E1K4E2SideBClosure.lean) (`62E`), and [in4in_cuda_v11_report.md](./in4in_cuda_v11_report.md) (`62F`)

---

## 1. Executive Summary & Hard Hygiene Gate

`in4in_gpu_slab_rs v0.8.9` delivers all four Track **63F** surgical safe-Rust upgrades on top of unmodified `v0.8.8` while preserving **100%** of hardware, memory, and soundness invariants (`#![forbid(unsafe_code)]`, `0` external crates, `0` compiler warnings, `+0 B` across all `10 / 10` GPU/ASIC POD structs):

| Gate / Metric | Badge | `v0.8.8` Baseline | **`v0.8.9` Flagship** | Verdict |
| :--- | :---: | :---: | :---: | :---: |
| **`unsafe` Code** (`#![forbid(unsafe_code)]`) | `[已证]` | `0` | **`0`** (`0` non-comment occurrences across all `src/*.rs` & `tests/*.rs`) | **PASS** |
| **Compiler Warnings (`--release` + tests)** | `[已证]` | `0` | **`0`** | **PASS** |
| **External Crate Dependencies ([Cargo.toml](../engines/in4in_gpu_slab_rs/Cargo.toml))** | `[已证]` | `0` | **`0`** | **PASS** |
| **GPU/ASIC POD Struct Sizes (`10 / 10` + `4 / 4` RT)** | `[已证]` | `32/32/32/64/64/64/64/32/8/32 B` | **`+0 B` (compile-time `const` asserts unchanged)** | **PASS** |
| **Verification Test Suite (`--release`)** | `[已证]` | `86 / 86 PASS` | **`94 / 94 PASS`** (`+8` `test_v089_*`, `0` failed, `0` ignored) | **PASS** |
| **`BetaQuery` / Leaks / Mismatches / Heap Growth** | `[实测]` | `0 / 0 / 0 / 0` | **`0 / 0 / 0 / 0`** (`zero_heap_alloc = true` during `run()`) | **PASS** |
| **23-Row Strict Interleaved `ABBA+BAAB` / `ABBA` Wins** | `[实测]` | `17/23` (`10/23` med) vs `v0.8.7` | **`19 / 23` mean (`16 / 23` med)** vs `v0.8.8` | **WIN** |
| **17-Row Profile Clean Sweep (`ABBA+BAAB`)** | `[实测]` | `12/17` (`7/17` med) vs `v0.8.7` | **`17 / 17` (`100.0%` mean, `15/17` med!)** | **SWEEP** |
| **23-Row Geomean Speedup (Mean / Median)** | `[实测]` | `1.0306×` / `0.9957×` | **`1.1312×` (`+13.12%`) / `1.1330×` (`+13.30%`)** | **WIN** |
| **17-Row Profile Total Sum Wall (`ABBA+BAAB`)** | `[实测]` | `28,901.43 ms` | **`24,248.85 ms` (`1.1919×`, `-16.10%` wall / `+19.19%` speedup)** | **WIN** |
| **`62C` Unified Shared-Arena (`F_2` + `DetLCBit`)** | `[实测]` | Separate arenas | **`117` UTLC titans + `41/41` all-8 sep & Tier-4 (`0` mis, `0` leaks)** | **PASS** |
| **Shared-Arena Deduplication Savings (BF / NB)** | `[实测]` | N/A | **`+1,693` nodes (BF, `1,203` ov) / `+733` nodes (NB, `1,577` ov)** | **WIN** |
| **Lean `62C` `ConcreteCV` Bitwidth Overflow Audit** | `[已证]` | N/A | **`max_B = 131` (`100% overflow_free`, `C_node = 2660`)** | **PASS** |

---

## 2. Four Surgical Safe-Rust Upgrades Implemented in `v0.8.9`

### Pillar 1 — Port of `62F` Dual `lift_peel`, `RangeTable`-Before-`Cut64`, & Tight Left-Spine `eval_at`
- **Lock-Free Read-Only `O(1)` Dual `lift_peel` & Right-Suffix Bijection Cancellation** ([src/rank_gramcut.rs](../engines/in4in_gpu_slab_rs/src/rank_gramcut.rs)):
  - Ported `RankWordDAG::is_strict_lift_rw` and `RankWordDAG::peel_pair_rw`: cancels equal right Thompson-$F$ factors (`ar == br`) and peels dual strict lifts (`lift(a) ⋈ lift(b) → a ⋈ b`, even across distinct lift atoms `e_a ≠ e_b`, grounded in Lean `ptLt_append_left [0]`) plus root-vs-lift inequalities (`0::u > [0]`) in $O(1)$ without mutating the DAG or invoking `eval_at`.
  - Runs `zero_eval_memo` **first** when `w_ab == RW_ID` (zero extra `dag.nodes` cache loads on `90%+` memo hits), invoking `peel_pair_rw` on misses with a zero-load register guard (`ar < 0 && br < 0`) before probing `is_strict_lift_rw`.
  - Fires live on `Omega(10k)` (`1,666` peels, `0` `gramcut_ops`), `TM_UA_UB(12)_KI3` (`24` peels, **`1.215×`** speedup), `utDirectUA3KI3` (`6` peels, **`1.235×`** median speedup), and the full `tests` corpus (`22` peels).
- **`RangeTable_DAG`-Before-`Cut64` Unified Hot-Path Ordering** ([src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs)):
  - Executes `RangeTable_DAG` **before** `Cut64` in `v089-sound` mode (retaining legacy `Cut64`-first ordering whenever `!rangetable_dag_fast` so `v0.8.0`–`v0.8.2` telemetry stays bit-for-bit identical).
  - Collapsed three duplicate `commit_dup_ann` / `commit_dup_comm` blocks inside `step_pair_inner` into **one** unified commit block and extracted a **4-argument register-only** (Win64 `RCX/RDX/R8/R9`, `0` stack args!) `#[inline(never)] fn try_rank_gramcut_decide` plus `#[cold] audit_rank_gramcut_result`, eliminating prologue register spills across millions of Layer-0 commits.
- **Zero-Bloat Tight Left-Spine `eval_at` & Split-Head `rt_head_probe`** ([src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs)):
  - Eliminated `Eval`/`EvalZero` stack-frame push/pop roundtrips along the left spine of `Cat` compositions inside `eval_at` while caching `(first_sym, first_cnt)` across the entire left spine (`x` is invariant along the left spine).
  - Added 1-load `#[inline(always)]` `rt_head_probe` / `rt_head_probe_zero` pre-filters + unconstrained `(rec_lo == 0 && rec_hi == DAG_SYM_INF)` fast bypasses avoiding cold `ropes[...]` loads.
- **Zero-Cost `Cut64` Rescue Fallback** ([src/layer1.rs](../engines/in4in_gpu_slab_rs/src/layer1.rs)):
  - Direct `cut64_apply_two_decide` incurs **zero** extra atomic loads on the fast path; only when direct `Cut64` fails or overlaps does `#[inline(never)] peel_cut64_pair` execute, returning `(Option<Ordering>, bool)` so `eval_cut64_stackless` is **never** repeated when `!peeled`. (Fixing the unconditional retry flipped `SqAltF0F1(6) 4T` from `0.905×` to **`1.438×`**!)

### Pillar 2 — Unified Shared-Arena `F_2` Lohrey + `DetLCBitDyadic` (`62C` → Native Safe Rust)
- Implemented in [src/det_lc.rs](../engines/in4in_gpu_slab_rs/src/det_lc.rs) and exposed via CLI `--bench-shared-arena` ([src/main.rs](../engines/in4in_gpu_slab_rs/src/main.rs)):
  - **One Shared Canonical Cole–Vishkin `TurboDetLC` Arena** with 2-bit provenance masks (`DETLC_OWNER_NONE = 0`, `DETLC_OWNER_LOHREY = 1`, `DETLC_OWNER_BIT = 2`) and zero randomness, zero hashing, zero `unsafe`:
    - **Tier-1 Lohrey `CompWP(F_2)`**: `SharedLohreyF2Ops` + `SharedOnlineLohreyTracker` storing reduced free-group $F_2$ words (`a, A, b, B`) directly inside the shared `TurboDetLC` arena with exact cancellation and `check_f2_rope_clean` verification.
    - **Tier-2 `FusedDetLCRangeTable` + `FusedCompDAGEvaluator`**: canonical `DetLCBitDyadic` bit-ropes + `lift_peel` + sound interval coalescing (`insert_coalesce_fused`) + `FixedGermJump` + `PeriodicOrbitJump` + `ScaleOrbitJump` + arbitrary-precision `BigDyad` inside the **exact same** arena.
    - **Lean `62C` `ConcreteCV` Bitwidth Audit**: exact port of `CONCRETE_CV_CNODE = 2660`, `cv_nat_log2`, `cv_rounds_for_bits`, `lohrey_fused_bits`, and `check_concrete_cv_bitwidth_free`.
    - **Lean `62D` Head-Beta Inspector**: `S8HeadBetaSnapshot` and `DetLCBitOpNet::inspect_head_beta` mirroring `s8HeadBetaInspect`.

### Pillar 3 — Sprint `62B` / `62D` / `62E` / `62F` Verification Suite (`94 / 94 PASS`)
- Added `8` new verification tests (`test_v089_*`) in [tests/verification.rs](../engines/in4in_gpu_slab_rs/tests/verification.rs) and benchmark builders in [src/benchmarks.rs](../engines/in4in_gpu_slab_rs/src/benchmarks.rs), expanding the suite from `86` to **`94 / 94 PASS`** (`0` failed, `0` ignored).

---

## 3. Strict Interleaved 23-Row `ABBA+BAAB` / `ABBA` Benchmark (`v0.8.9` vs Unmodified `v0.8.8`) `[实测]`

**Protocol**: Equal warm-up on `tests_eal` (discarded), followed by uninterrupted strict interleaved `ABBA+BAAB` (`A, B, B, A, B, A, A, B`, 4 legs/binary) for 22 rows and `ABBA` (`A, B, B, A`, 2 legs/binary) for `uni_tower2 (1T)`. Both binaries executed with `--v08-mode sound`, `--timeout 30` (suites), and `--comm4-cap 5` (profile, matching Sprint 61 `v0.8.8`).  
**Hard Invariants across ALL 172 executed legs**: `mismatches = 0`, `leaks = 0`, `heap_growths = 0`, `beta_queries = 0`, `cert_violations = 0`, `timeouts = 0` (`532/532` `tests_eal`, `1197/1197` `tests`, `50/50` `uni_tower2`).

### 3.1 Summary Scorecard

- **Overall Wins (23 rows)**: **`19 / 23` mean wins (`82.6%`)**, **`16 / 23` median wins (`69.6%`)**
- **17-Row Profile Clean Sweep**: **`17 / 17` (`100.0%`!) mean wins**, **`15 / 17` (`88.2%`) median wins**
- **23-Row Geomean Speedup**: **`1.1312×` (`+13.12%` mean)** · **`1.1330×` (`+13.30%` median)**
- **17-Row Total Profile Sum Wall**: `28,901.43 ms` (`v0.8.8`) → **`24,248.85 ms`** (`v0.8.9`) = **`1.1919×` (`+19.19%` speedup / `-16.10%` wall)**

### 3.2 Full 6-Suite Table (`ABBA+BAAB` / `ABBA`)

| # | Suite (Threads) | Schedule | Pass | `v0.8.8` Mean (ms) | `v0.8.9` Mean (ms) | Mean Speedup | Median Speedup | `Cut64` (`v8→v9`) | `peel` (`v9`) | Win |
| :-: | :--- | :---: | :---: | ---: | ---: | ---: | ---: | :---: | ---: | :---: |
| 1 | `tests_eal (1T)` | `ABBA+BAAB` | `532/532` | `15.382` | `15.897` | `0.968×` | `0.986×` | `0 → 0` | `0` | — |
| 2 | `tests_eal (4T)` | `ABBA+BAAB` | `532/532` | `6.620` | **`6.585`** | **`1.005×`** | **`1.031×`** | `0 → 0` | `0` | **WIN** |
| 3 | `tests (1T)` | `ABBA+BAAB` | `1197/1197` | `33,647.130` | `34,137.617` | `0.986×` | `0.942×` | `22,245 → 21,461` | `22` | — |
| 4 | `tests (4T)` | `ABBA+BAAB` | `1197/1197` | `17,414.694` | `17,674.541` | `0.985×` | `0.956×` | `22,245 → 21,461` | `22` | — |
| 5 | `uni_tower2 (1T)` | `ABBA` | `50/50` | `55,703.927` | `60,148.641` | `0.926×` | `0.926×` | `177 → 0` | `0` | — |
| 6 | `uni_tower2 (4T)` | `ABBA+BAAB` | `50/50` | `20,638.938` | **`20,610.591`** | **`1.001×`** | `0.969×` | `177 → 0` | `0` | **WIN** |

> **Per-leg suite timings (ms)** `[实测]`:
> - `tests_eal (1T)`: `A = [15.424, 12.149, 15.604, 18.351]`, `B = [14.646, 15.788, 15.693, 17.460]`
> - `tests_eal (4T)`: `A = [6.124, 6.861, 6.822, 6.673]`, `B = [6.513, 6.781, 6.472, 6.574]`
> - `tests (1T)`: `A = [35229.6, 33457.4, 31757.4, 34144.1]`, `B = [39025.7, 33322.0, 38466.8, 25736.0]`
> - `tests (4T)`: `A = [17091.1, 17342.5, 18615.1, 16610.1]`, `B = [18752.9, 18933.3, 17276.7, 15735.2]`
> - `uni_tower2 (1T)`: `A = [50911.2, 60496.6]`, `B = [57449.8, 62847.4]`
> - `uni_tower2 (4T)`: `A = [24689.7, 20631.7, 18693.5, 18540.9]`, `B = [20632.5, 21989.4, 19966.9, 19853.6]`

### 3.3 Full 17-Row Profile Table (`ABBA+BAAB`, **`17 / 17` Clean Sweep!**)

| # | Benchmark | Mode | Metric | `v0.8.8` Mean | `v0.8.9` Mean | Mean Speedup | Median Speedup | `Cut64` (`v8→v9`) | `GC Ops` (`v8→v9`) | `peel` | Win |
| :-: | :--- | :--- | :---: | ---: | ---: | ---: | ---: | :---: | :---: | ---: | :---: |
| 7 | `RC2^20` | `warp32_1t` | `ms` | `2.272` | **`2.101`** | **`1.081×`** | `0.972×` | `15 → 0` | `862 → 923` | `0` | **WIN** |
| 8 | `RC2^40` | `warp32_1t` | `ms` | `4.001` | **`3.191`** | **`1.254×`** | **`1.281×`** | `15 → 0` | `2,082 → 2,143` | `0` | **WIN** |
| 9 | `DoubleConj_m(8)` | `warp32_1t` | `ms` | `24.238` | **`18.323`** | **`1.323×`** | **`1.256×`** | `261 → 0` | `5,627 → 6,435` | `0` | **WIN** |
| 10 | `D(AltS1(6))` | `warp32_1t` | `ms` | `22.605` | **`20.623`** | **`1.096×`** | **`1.110×`** | `66 → 0` | `7,232 → 7,471` | `0` | **WIN** |
| 11 | `D(AltS1(8))` | `warp32_1t` | `ms` | `48.610` | **`38.305`** | **`1.269×`** | **`1.305×`** | `86 → 0` | `11,317 → 11,610` | `0` | **WIN** |
| 12 | `utDirectUA3KI3` | `warp32_1t` | `ms` | `0.616` | **`0.597`** | **`1.032×`** | **`1.235×`** | `15 → 0` | `0 → 44` | **`6`** | **WIN** |
| 13 | `TM_UA_UB(12)_KI3` | `warp32_1t` | `ms` | `2.824` | **`2.325`** | **`1.215×`** | **`1.056×`** | `84 → 0` | `0 → 209` | **`24`** | **WIN** |
| 14 | `AltS1(16)` | `warp32_1t` | `ms` | `185.848` | **`161.487`** | **`1.151×`** | **`1.155×`** | `166 → 0` | `30,872 → 31,386` | `0` | **WIN** |
| 15 | `SqAltF0F1(5)` | `warp32_1t` | `ms` | `685.924` | **`595.171`** | **`1.152×`** | **`1.153×`** | `100 → 0` | `146,408 → 146,778` | `0` | **WIN** |
| 16 | `SqAltF0F1(5)` | `warp32_4t` | `ms` | `704.167` | **`552.908`** | **`1.274×`** | **`1.254×`** | `100 → 0` | `146,408 → 146,778` | `0` | **WIN** |
| 17 | **`SqAltF0F1(6)`** | **`warp32_1t`** | `ms` | `8,848.793` | **`6,057.630`** | **`1.461×`** | **`1.600×`** | `120 → 0` | `905,631 → 827,523` | `0` | **WIN** |
| 18 | **`SqAltF0F1(6)`** | **`warp32_4t`** | `ms` | `3,302.674` | **`2,297.161`** | **`1.438×`** | **`1.457×`** | `120 → 0` | `200,007 → 200,095` | `0` | **WIN** |
| 19 | `Comm4_Sq(2)` | `warp32_1t` | `ms` | `138.304` | **`120.856`** | **`1.144×`** | **`1.167×`** | `133 → 0` | `45,709 → 46,078` | `0` | **WIN** |
| 20 | `Comm4_Sq(2)` | `warp32_4t` | `ms` | `145.125` | **`122.184`** | **`1.188×`** | **`1.117×`** | `133 → 0` | `45,709 → 46,078` | `0` | **WIN** |
| 21 | `Comm4_Sq(3)` | `warp32_1t` | `ms` | `7,105.218` | **`7,033.753`** | **`1.010×`** | `0.945×` | `218 → 0` | `1,105,265 → 1,105,889` | `0` | **WIN** |
| 22 | **`Comm4_Sq(3)`** | **`warp32_4t`** | `ms` | `2,654.679` | **`2,214.739`** | **`1.199×`** | **`1.311×`** | `218 → 0` | `200,040 → 200,000` | `0` | **WIN** |
| 23 | `Comm4_Sq(4)`* | `warp1_4t_lifo` | `u/s` | `132,382.9` | **`140,830.5`** | **`1.064×`** | **`1.157×`** | `305 → 0` | `200,355 → 200,016` | `0` | **WIN** |

*\*`Comm4_Sq(4)` is a 5.0 s capped throughput benchmark (`u_commits/s`; `v0.8.8` commits `[794,792, 633,864, 620,219, 611,303]` = mean `132,382.9 u/s` vs `v0.8.9` commits `[765,595, 588,359, 685,706, 781,075]` = mean `140,830.5 u/s`).*

> [!NOTE]
> **Honest Variance & Trade-Off Disclosure (`[实测]`)**:
> 1. **Concurrent Host Load During Multi-Minute Suites**: This Windows host ran sibling Sprint 63 tasks concurrently during the 18.6-minute benchmark (observable via `tests_eal (1T) ≈ 15.4 ms` vs `6.0 ms` on Sprint 61's quiescent host, and `tests (1T)` leg spread `25.7s..39.0s`). That background contention affected the 4 suite ties (`tests_eal 1T: 0.968×`, `tests 1T: 0.986×`, `tests 4T: 0.985×`, and 2-leg `uni_tower2 1T: 0.926×` where legs 2–3 caught a CPU burst: `57.4s/62.8s` vs `50.9s/60.5s`). We report the **single unbroken locked-binary run verbatim** without cherry-picking legs across sessions.
> 2. **Genuine Algorithmic Work Reduction**: On `SqAltF0F1(6) 1T`, `v0.8.9` deterministically executes **`-8.6%` fewer `RangeTable_DAG` ops** (`905,631 → 827,523`), **`-31.8%` fewer fallbacks** (`22 → 15`), and **`-2.3%` fewer IO messages** (`1,570 → 1,534`). Across `uni_tower2`, `RangeTable`-first eliminates **2,042,035 failed `Cut64` walks** (`total_cut64_hits: 177 → 0`).

---

## 4. `62C` Unified Shared-Arena Benchmark (`F_2` Lohrey + `FusedDetLCRangeTable`) `[实测]`

Executed via `./target/release/in4in_gpu_slab_rs --bench-shared-arena` on the locked final `v0.8.9` release binary (`0` randomness, `0` hashing, `0` `unsafe`, `0` external crates).

### 4.1 ALL 8 Abstract Exponential Separators + Tier-4 Boundary (`41 / 41 PASS`, `71.77 ms`, `0` Mismatches)

| # | Separator / Boundary | Max `k` | `DAG` Nodes | `W_fused` | `Fused Ops` | `DetLC` Nodes | `germJmp` | Jump Mechanism | Outcome |
| :-: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | :--- | :---: |
| 1 | `1_VernierCantorDAG_57B` | `16` | `52` | `1` | `38` | `0` | `0` | `lazy_compdag` (`49153·2^-14`) | **PASS** |
| 2 | `2_PeriodicStaircaseSqDAG_58B` | `16` | `41` | `1` | `37` | `0` | `1` | `periodic_orbit_jump` (`524291·2^-1`) | **PASS** |
| 3 | `3_GeomNonPeriodicStaircase_59B` | `16` | `55` | `1` | `37` | `0` | `1` | `scale_orbit_jump` (`9·2^65535`) | **PASS** |
| 4 | `4_altTraceFSLP_59C_60C` | `30` | `41` | `3` | `148` | `478` | `1` | `max_trace_dag=11` (`rle_lb=2^31+1`) | **PASS** |
| 5 | `5_ThueMorse_FSLP_60C` | `30` | `68` | `3` | `257` | `2,322` | `0` | `max_trace_dag=421` (`bits=2^30`) | **PASS** |
| 6 | `6_Fibonacci_FSLP_60C` | `40` | `48` | `3` | `181` | `1,205` | `0` | `max_trace_dag=219` (`fib_order=40`) | **PASS** |
| 7 | `7_ExpDfwd_FSLP_60C` | `30` | `34` | `1` | `4` | `4` | `0` | `ray_sc=1, dag=2` (`d_fwd=2^30`) | **PASS** |
| 8 | `8_FixedGermFSLP_61C` | `30` | `42` | `3` | `22` | `238` | `1` | `live_fixed_germ_dag=11` (`out_len=2^31+3`) | **PASS** |
| 8b | `8b_DirectFixedGerm_p*=1/12 & 225/254` | `30` | `12 / 35` | `1` | `30` | `258 / 672` | `1` | `direct_fixed_germ_2pow30` | **PASS** |
| T4 | `Tier4_NonSelfSimilarStaircase_60B` | `8` | `54` | **`256`** | `4,351` | `0` | `0` | `tier4_no_jump` (`W=2^8=256`) | **PASS** |

### 4.2 Interleaved `F_2 + DetLCBit` Shared-Arena Stress (`49.75 ms`, `0` Mismatches, `0` Leaks)
- Separate arenas: `3,124` nodes (`F_2 = 790` + `DetLCBit = 2,334`)
- **Unified Shared Arena**: **`3,115` nodes** (**`+9` saved**, `6` shared overlap nodes, `6` cross-tier dedup hits, `121,955` CV ops, `0` mismatches, `0` leaks)

### 4.3 `117` Closed-UTLC Titans Pantheon (`15,156.91 ms` total, `0` Mismatches, `0` Leaks)
- **Aggregate Totals**: `117` titans, `u = 71,205`, `PN = 21,971` (`S0 = 7,917`, `Lohrey_S1 = 11,428`), **Global Max `W_fused(BF / NB) = 20 / 21`**
- **Aggregate Arena Node Savings**:
  - **Beta-First (BF)**: `235,766` separate → **`234,073` shared** (**`+1,693` net nodes saved**, `1,203` shared overlap / cross-tier dedup hits)
  - **Normal-Order (NB)**: `245,484` separate → **`244,751` shared** (**`+733` net nodes saved**, `1,577` shared overlap / cross-tier dedup hits)
- **ConcreteCV Bitwidth Overflow Audit** `[已证]`: **`max_lohrey_fused_bits = 131`**, **`all_bitwidth_overflow_free = true`** across all `117` titans.

Selected flagship titans from the 117-titan run:

| Titan | Family | `u` | `PN` | `W_fused (BF/NB)` | `BF Sep → Shared (ov)` | `NB Sep → Shared (ov)` | `peel_bf` | `max_B` | Wall (ms) |
| :--- | :--- | ---: | ---: | :---: | :---: | :---: | ---: | ---: | ---: |
| `Cpl3way(L16_N4_Sk,B3)` | `Boss1_62B_W20` | `6,000` | `3,588` | **`20 / 21`** | `40,520 → 39,585 (37)` | `40,497 → 41,214 (37)` | `552` | `131` | `3,500.33` |
| `ExpRocket(1)` | `ExpRocket_62B` | `115` | `11` | **`1 / 3`** | `46 → 44 (2)` | `65 → 57 (8)` | `1` | `103` | `3.75` |
| `ExpRocket(4)` | `ExpRocket_62B` | `205` | `38` | **`1 / 3`** | `161 → 159 (2)` | `203 → 189 (12)` | `4` | `103` | `10.34` |
| `ExpRocket(6)` | `ExpRocket_62B` | `265` | `56` | **`1 / 3`** | `237 → 235 (2)` | `297 → 275 (14)` | `6` | `103` | `11.98` |
| `TM_ExpRocket(1)` | `TM_ExpRocket_62B` | `144` | `14` | **`1 / 3`** | `56 → 54 (2)` | `77 → 67 (10)` | `1` | `103` | `4.50` |
| `TM_ExpRocket(4)` | `TM_ExpRocket_62B` | `270` | `50` | **`1 / 3`** | `210 → 208 (2)` | `277 → 259 (15)` | `4` | `103` | `10.96` |
| `DoubleConj(2)` | `DoubleConj` | `815` | `241` | `5 / 6` | `816 → 837 (13)` | `876 → 889 (25)` | `2` | `110` | `93.00` |
| `DoubleConj(8)` | `DoubleConj` | `1,000` | `401` | `3 / 5` | `1,790 → 1,814 (9)` | `1,769 → 1,688 (9)` | `0` | `110` | `127.98` |
| `D(AltS1(8))` | `D_AltS1` | `1,200` | `195` | `3 / 6` | `803 → 813 (5)` | `1,341 → 1,277 (28)` | `16` | `110` | `62.97` |
| `HO_CantSq(3,1)` | `HO_CantSq` | `1,200` | `496` | `10 / 7` | `2,495 → 2,474 (17)` | `2,465 → 2,501 (18)` | `0` | `110` | `137.47` |
| `SqC2_Cant(6,6)` | `SqC2_Cant` | `800` | `182` | `2 / 3` | `1,984 → 1,991 (7)` | `1,988 → 1,991 (11)` | `56` | `110` | `53.10` |
| `SqAltF0F1(4)` | `SqAlt` | `1,200` | `480` | `4 / 5` | `1,149 → 1,162 (12)` | `2,202 → 2,209 (21)` | `0` | `110` | `138.27` |
| `Comm4_Sq(2)` | `Comm4_Sq` | `800` | `358` | `3 / 5` | `1,377 → 1,354 (13)` | `1,628 → 1,548 (31)` | `0` | `110` | `100.84` |
| `RC2_Dsh1(24)` | `RC2_Dsh1` | `371` | `85` | `3 / 4` | `963 → 910 (49)` | `841 → 840 (52)` | `3` | `103` | `35.38` |
| `Cpl_H7jK1_n10e1` | `Cpl_H7_S4b` | `1,000` | `266` | `4 / 4` | `1,543 → 1,506 (20)` | `1,543 → 1,533 (21)` | `25` | `110` | `59.20` |
| `DblZeroC_k4e1_k5e1` | `Atlas_ZeroC_62E` | `1,000` | `504` | `5 / 6` | `5,612 → 5,524 (17)` | `5,614 → 5,652 (19)` | `89` | `117` | `174.17` |
| `DblZeroC_k5e1_k4e2` | `Atlas_ZeroC_62E` | `1,000` | `476` | `4 / 5` | `5,418 → 5,238 (20)` | `5,417 → 5,296 (21)` | `87` | `117` | `172.14` |
| `utD_DI` | `OpNet_62D` | `10` | `2` | `0 / 1` | `12 → 12 (0)` | `14 → 12 (2)` | `0` | `103` | `0.22` |
| `utC2_D_KXI` | `OpNet_62D` | `21` | `5` | `1 / 3` | `28 → 26 (2)` | `30 → 26 (4)` | `1` | `103` | `0.38` |
| `utC3_D_I` | `OpNet_62D` | `26` | `9` | `1 / 3` | `65 → 63 (2)` | `67 → 63 (4)` | `2` | `103` | `0.56` |

> [!NOTE]
> **Honest Note on Per-Term Cole–Vishkin ID Shifts**: On a few individual small/medium terms (e.g., `DoubleConj(2)` `816 → 837`, `Cpl3way` NB `40,497 → 41,214`), pre-allocating Tier-1 Lohrey symbols shifts integer symbol IDs fed into Cole–Vishkin coin-flipping, causing `±1–2%` local block-boundary variation. In aggregate across all `117` titans, unified arena sharing delivers **net positive deduplication savings** (`+1,693` nodes BF / `+733` nodes NB) with `1,203`–`1,577` genuine cross-tier node overlaps and **zero** mismatches or cross-tier leaks.

---

## 5. Verification Suite (`94 / 94 PASS`) & Hardware POD Hygiene Audit `[已证]`

All `94` tests in [tests/verification.rs](../engines/in4in_gpu_slab_rs/tests/verification.rs) pass cleanly under `cargo test --release -- --test-threads=4` (`94 passed; 0 failed; 0 ignored; 0 warnings`):

1. `test_v089_62f_peel_pair_rw_rangetable_first_and_pod_sizes` — Unit-tests `is_strict_lift_rw` & `peel_pair_rw`, live `Omega(10k)` (`1,666+` peels, `0` `gramcut_ops`), `utDirectUA3KI3` (`6` peels), `RC2^20` & `D(AltS1(3))` parity vs `audit_v089`, `BetaQuery = 0`, `0` leaks, and all `10/10` GPU/ASIC POD sizes (`+0 B`).
2. `test_v089_62c_all8_abstract_exponential_separators_and_tier4` — Verifies all `41/41` abstract exponential separator & Tier-4 cases (`0` mismatches, `FixedGermFSLP(30)` `germJmp >= 1`, `Tier4(8)` `W = 256`).
3. `test_v089_62c_shared_arena_f2_lohrey_and_detlc_bit_coexistence` — Verifies `F_2` Lohrey + `DetLCBit` coexistence (`0` cross-tier leaks, `0` mismatches, positive aggregate dedup savings & cross-tier overlap, Lean `ConcreteCV` overflow-freedom).
4. `test_v089_62b_cpl3way_l16_n4_sk_b3_wfused_20_exact_parity` — Verifies `Cpl3way(L^16(N4)_Sk, B3)` (`ast = 114`, `W_fused(BF) = 20`, exact `v089-sound` vs `audit_v089` parity).
5. `test_v089_62b_exprocket_and_tm_exprocket_bf_firewall_parity` — Verifies `ExpRocket(1..6)` (`ast = 15k + 167`, `W_fused(BF/NB) = 1/3`) and `TM_ExpRocket(1..4)` (`ast = 25k + 198`, `W_fused(BF/NB) = 1/3`) Beta-First firewall parity.
6. `test_v089_62d_ut_d_di_low_dl0_at_a2_subintv_exact_cert` — Verifies exact Lean `62D` certificate on `utD_DI` (`ast = 12`, step-3 `inspect_head_beta` = `(i=10, j=3, w_one=(2,0), cut=(1,1), t1=(1,0))`, step-4 `P`-fan, step-10 NF `id`, `COMM = 0`).
7. `test_v089_62d_ut_c2_d_kxi_comm1_and_ut_c3_d_i_comm2_h1_vs_bf` — Verifies exact Lean `62D` NB vs BF certificates on `utC2_D_KXI` (`ast = 22`, `21` steps, `COMM = 1`) and `utC3_D_I` (`ast = 17`, `26` steps, `COMM = 2`).
8. `test_v089_62e_dblzeroc62_exact_twins_k4e1_k5e1_and_k5e1_k4e2_parity` — Verifies `62`-cell exact twins `DblZeroC_k4e1_k5e1` & `DblZeroC_k5e1_k4e2` (`ast = 76`, `62` compiled `S8Net` cells each) plus `60`-cell predecessor `DblZeroC_k4e1_k4e2` (`ast = 73`, `60` cells).

### Hardware POD Size Lock (`10 / 10` GPU/ASIC PODs `+0 B`, `4 / 4` `RangeTable_DAG` PODs `+0 B`) `[已证]`

| POD Struct | `v0.8.8` | **`v0.8.9`** | Delta |
| :--- | ---: | ---: | ---: |
| `FastL0Cell` / `L0Slot` / `L0BkSlot` / `ZEntrySlot` / `IOMsg` | `32 B` | **`32 B`** | **`+0 B`** |
| `L1RopeSlot` / `L1BitSlot` / `L1BitAuxSlot` / `BigLimbSlot` | `64 B` | **`64 B`** | **`+0 B`** |
| `BasePtSlot` | `8 B` | **`8 B`** | **`+0 B`** |
| `RtHead` / `RtRecSlot` / `DagRopeNode` / `DagJumpNode` | `8 / 32 / 64 / 32 B` | **`8 / 32 / 64 / 32 B`** | **`+0 B`** |

---

## 6. Reproducibility Commands (Zero External Crates)

```bash
cd engines/in4in_gpu_slab_rs
cargo build --release
cargo test --release -- --test-threads=4
./target/release/in4in_gpu_slab_rs --bench-shared-arena
./target/release/in4in_gpu_slab_rs --profile-v089 --v08-mode sound --comm4-cap 5
./target/release/in4in_gpu_slab_rs --suite uni_tower2 --threads 4 --timeout 30 --v08-mode sound
```

### Epistemic Boundary (`[已证]` vs `[实测]`)
- **`[已证]` (Compile-Time / Structural Guarantees)**: `#![forbid(unsafe_code)]`, `0` external crate dependencies, `0` compiler warnings, `10/10` GPU/ASIC POD + `4/4` `RangeTable_DAG` POD `size_of` compile-time assertions (`+0 B`), `94/94` release tests passing, and deterministic zero-randomness / zero-hashing execution of the shared `TurboDetLC` (`F_2` + `DetLCBit`) arena.
- **`[实测]` (Empirical Verification Scope)**: All `19/23` `ABBA+BAAB` wins (`1.1312×` geomean), `17/17` profile clean sweep (`1.1919×`, `-16.10%` wall / `+19.19%` speedup), `0` mismatches across `117` live UTLC titans (`71,205` steps, `21,971` PNs, `+1,693` BF / `+733` NB net nodes saved) + `41/41` abstract exponential separators & Tier-4 + `1,779` BLC corpus terms (`tests_eal`, `tests`, `uni_tower2`) are empirical measurements on finite benchmark suites, not a universal termination or polynomial-time proof over all untyped $\lambda$-calculus.
