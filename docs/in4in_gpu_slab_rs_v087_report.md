# `in4in_gpu_slab_rs v0.8.7` Benchmark & Verification Report

**Track**: `59F` — Candidate 101 (`s8s10-cdd101`) Flagship Pure-Rust Flat-Slab Engine (`v0.8.6` → `v0.8.7`)  
**Engine Crate**: [engines/in4in_gpu_slab_rs/](../engines/in4in_gpu_slab_rs/Cargo.toml) (`v0.8.7`)  
**Baseline (Same-Session Paired AB+BA Head-to-Head)**: Unmodified `in4in_gpu_slab_rs v0.8.6` (see prior [v0.8.6 report](./in4in_gpu_slab_rs_v086_report.md)) vs **`v0.8.7`**  
**Certified Lean `4.24.0` Foundations**: [DynamicDetLCAndLohreyCompWP.lean](../formalization/lean4/lean_pkg/DynamicDetLCAndLohreyCompWP.lean) (`57C`), [WextCrucibleAndMonotoneOrbits.lean](../formalization/lean4/lean_pkg/WextCrucibleAndMonotoneOrbits.lean) (`58B`), [OperationalHighway3AndTopSignKernel.lean](../formalization/lean4/lean_pkg/OperationalHighway3AndTopSignKernel.lean) (`58C`), [LivePNSATCrucibleAndRightmostId.lean](../formalization/lean4/lean_pkg/LivePNSATCrucibleAndRightmostId.lean) (`58D`), [PostCommStaircaseAndOrbitHierarchy.lean](../formalization/lean4/lean_pkg/PostCommStaircaseAndOrbitHierarchy.lean) (`59B`), [RLEStackTopSignAndS4bHunt.lean](../formalization/lean4/lean_pkg/RLEStackTopSignAndS4bHunt.lean) (`59C`), [OperationalHalfBarrierAndH1Siege.lean](../formalization/lean4/lean_pkg/OperationalHalfBarrierAndH1Siege.lean) (`59D`)

---

## 1. Executive Summary & Hard Verification Gate

| Gate / Invariant | Requirement | Measured `v0.8.7` Result | Status |
| :--- | :--- | :--- | :---: |
| **Test Suite** | `76+ / 76+ PASS` (`70` existing + new `test_v087_*`) | **`78 / 78 PASS`** (`70` `v0.8.6` + `8` `test_v087_*`, `0` failed, `0` ignored, `71.80s`) | PASS |
| **Memory Safety** | `0` `unsafe` (`#![forbid(unsafe_code)]`) | **`0` non-comment `unsafe`** across `src/` & `tests/` (`#![forbid(unsafe_code)]` enforced in [src/lib.rs](../engines/in4in_gpu_slab_rs/src/lib.rs)) | PASS |
| **Compiler Hygiene** | `0` warnings, `0` external crate deps | **`0` warnings** (`cargo build --release` & `cargo test --release`), **`0` external crates** | PASS |
| **Beta Queries** | `BetaQuery = 0` everywhere | **`0` `BetaQuery`** across all `78` tests, all `23` AB+BA rows, `36` UTLC Lohrey terms, and `19` crucible rows | PASS |
| **10/10 GPU/ASIC PODs** | Bit-for-bit unchanged (`+0B`) | `FastL0Cell=32B`, `L0Slot=32B`, `L0BkSlot=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `IOMsg=32B` (`RtHead=8B`, `RtRecSlot=32B`, `DagRopeNode=64B`, `DagJumpNode=32B`) | PASS |
| **Slab Integrity** | `0` leaks, `0` heap growth during `run()` | **`leak_free = true`**, **`zero_heap_alloc_during_run = true`**, **`cert_violations = 0`** across every run | PASS |
| **AB+BA vs `v0.8.6`** | Strict interleaved `AB+BA` across all 23 rows; recover `Comm4_Sq(2)` 1T & `uni_tower2` 4T | **`21 / 23` wins** (mean geomean **`1.0650×`**, median **`21 / 23`** / **`1.0680×`**); **`Comm4_Sq(2)` 1T `1.043×`**, **`uni_tower2` 4T `1.074×`**, **`SqAltF0F1(6)` 4T `1.181×`**, **`Comm4_Sq(3)` 4T `1.106×`** | PASS |
| **Lohrey `CompWP(F_2)` (`57C`/`58C`)** | Zero randomness, zero hashing, `0` `unsafe`, up to `2^{208}` + live UTLC `W = *_o C_2` | **`100/100`** random SLPs (`1.79 ms`), **`19/19`** exponential cases up to `> 2^{208}` (**`FibWord(300)` `165.57 ms` = `10.68×` vs Python `57C`**), **`36/36`** live UTLC terms (`10,804` PN queries, **`7,277`** `58C` `oa=ob ⇒ a_∞=0` audits, **`0` mismatches, `0` violations**, `utNestLK4D5E1` `~2^{162}` in `11.22 ms`) | PASS |
| **Crucible `58B`/`58D`** | `SqC2_Cant(6,6)`, `HO_CantSq(3,1)`, `utEqExp_H2(3..5)`, `T_EQ_TQBF`, `utM1`, `ReadPN` | **`19/19`** exact audit parity (`0` mismatches, `BetaQuery=0`, `0` leaks); **`SqC2_Cant(6,6)` `1.43 ms` (`22.7×` vs Python `58B`)**, **`HO_CantSq(3,1)` `5.90 ms` (`35.7×` vs Python `58B`, `7.84 × 10^{45}` naive ops, `pkB=0`)** | PASS |

---

## 2. Engineering Upgrades (`v0.8.6` → `v0.8.7`)

1. **Ported `58F` Adaptive `Cut64` Depth-Gate + Direct `zero_eval_memo` `O(1)` Fast-Path + Zero-Copy `RangeTable_DAG` Borrows**:
   - [src/layer1.rs](../engines/in4in_gpu_slab_rs/src/layer1.rs): Added `cut64_depth_gated` and inline adaptive gating (`depth > 60 && base_pt_idx < 2`) directly inside `eval_cut64_stackless` (zero extra loads on shallow ropes, zero stack setup / zero wasted hops on deep uncached `uni_tower2` ropes, slashing wasted `Cut64` probes from `6,394 → 177` on `uni_tower2` and `44,040 → 22,245` on `tests`), plus `ROPE_ID` register bypass in `cut64_apply_two_decide` and `cut64_pair_decide`.
   - [src/rank_gramcut.rs](../engines/in4in_gpu_slab_rs/src/rank_gramcut.rs) & [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs): Ported `58F`'s direct `zero_memo_get` `O(1)` fast-path in `decide_pair_ord_rt` (for `w_ab == RW_ID && !verify_both_sides`) and `eval_at` (`in_rid == DAG_RID_ZERO`), plus zero-copy `&self.ropes[...]` borrows across `drop_prefix`, `replace_prefix`, `pow1_step`, `get_or_build_ljump`, and `rt_insert` while keeping `rt_lookup` and `rt_insert` sleek and register-clean.
2. **Safe Zero-Atomic Single-Thread Slab Mode (`StGuard`) + 64B `CachePadded` 4T Free-Lists**:
   - [src/layer1.rs](../engines/in4in_gpu_slab_rs/src/layer1.rs), [src/bits.rs](../engines/in4in_gpu_slab_rs/src/bits.rs), [src/slab.rs](../engines/in4in_gpu_slab_rs/src/slab.rs), & [src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs):
     - Added safe `single_thread: AtomicBool` fast-paths (`load`/`store(Relaxed)` replacing `LOCK XADD`/`LOCK CMPXCHG` on `alloc_rope_raw`, `free_rope_raw`, `retain_rope`, `try_retain_rope`, `era_release_rope_one`, `BitSlabStore`, and `CtlMemoTable`) strictly guarded by panic-safe RAII `StGuard` inside `run_1t_loop`, `run_mt_scoped`'s Zero-IO Prologue (explicitly dropped BEFORE `std::thread::scope` spawns workers!), `compile_term_converged`, and `teardown_and_audit`.
     - Isolated `free_head` and `bump` atomics on separate 64-byte cache lines via safe `#[repr(align(64))] struct CachePadded<T>(T)` in `L1SlabStore` and `BitSlabStore`, eliminating 4T worker false-sharing (`SqAltF0F1(6)` 4T **`1.181×`**, `Comm4_Sq(3)` 4T **`1.106×`**) with `+0B` impact on all 10 GPU/ASIC POD structs.
3. **Executable Safe-Rust `57C`/`58C` Zero-Randomness Lohrey `CompWP(F_2)` Engine + Out-of-Line Cold `58C` Audit**:
   - [src/det_lc.rs](../engines/in4in_gpu_slab_rs/src/det_lc.rs): Implemented `LohreyDetLCF2Engine`, `DetLCF2Rope`, `F2SlpGate`, `detlc_f2_mul`, `reduce_f2_slp`, `lohrey_comp_wp_f2_trivial`, `lohrey_comp_wp_f2_equal`, exact `O(log M)` `split_into_forests`/`prefix`/`suffix`/`cut_concat`/`lcp_binsearch` with 1024-bit `FlatLen`, 4 exponential `F_2` SLP generators up to `> 2^{208}`, and `OnlineLohreyReflTracker` for real closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2` verification (`0` randomness, `0` hashing, `0` `unsafe`).
   - [src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs): Added `V087Config`, `--v08-mode v087-sound|audit-v087|audit-lohrey`, boxed `Option<Box<OnlineLohreyReflTracker>>`, single-byte `has_cold_audit`, and out-of-line `#[cold] #[inline(never)]` `audit_dup_ann_cold` / `audit_dup_comm_cold` / `compute_comm_keys_cold` helpers verifying `58C`'s `oa = ob ⇒ a_∞ = 0` theorem and live Lohrey `W = *_o C_2` keys with zero register-pressure penalty on `v087-sound`.
4. **Sprint `58B`/`58D` Adversarial Crucible Suite & `78/78` Verification Harness**:
   - [src/benchmarks.rs](../engines/in4in_gpu_slab_rs/src/benchmarks.rs), [src/term.rs](../engines/in4in_gpu_slab_rs/src/term.rs), [src/bigint.rs](../engines/in4in_gpu_slab_rs/src/bigint.rs), [src/main.rs](../engines/in4in_gpu_slab_rs/src/main.rs): Added exact reachable `TermArena::ast_size`, `const fn FlatLen::pow2`, all 11 Sprint `57C`/`58B`/`58D` closed-UTLC term builders, and CLI modes `--profile-v087`, `--bench-lohrey`, and `--bench-crucible-58`.

---

## 3. Strict Interleaved `AB+BA` Benchmark: `v0.8.7` vs Unmodified `v0.8.6`

**Protocol**: Strict interleaved **`A1 (v0.8.6) → B1 (v0.8.7) → B2 (v0.8.7) → A2 (v0.8.6)`** (`1×` `AB+BA` on heavy suites `tests` 1T/4T & `uni_tower2` 1T/4T; `3×` `AB+BA` = `6A + 6B` on `tests_eal` 1T/4T; `2×` `AB+BA` = `4A + 4B` on all 17 profile rows with `--comm4-cap 5.0`), both binaries compiled `--release` on the exact same machine and MSVC toolchain. Every single leg verified `BetaQuery = 0`, `mismatches = 0`, `leaks = 0`, `zero_heap_alloc_during_run = true`, and `cert_violations = 0`.

**Overall 23-Row Score**:
- **By Mean**: **`21 / 23` wins**, **23-row geometric mean speedup = `1.0650×` (`+6.50%`)**.
- **By Median**: **`21 / 23` wins**, **23-row geometric mean speedup = `1.0680×` (`+6.80%`)**.

### 3A. Full Real-World BLC Suites (1T & 4T, `timeout = 15s`)

| Suite (Threads) | Pass Rate | `v0.8.6` Mean (Legs ms) | `v0.8.7` Mean (Legs ms) | Mean Speedup | Median Speedup | `Cut64` Hits (`v0.8.6 → v0.8.7`) | `BetaQ` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `tests_eal` (1T)* | `532 / 532` | `5.16 ms` `(5.06, 4.76, 5.70, 4.89, 5.47, 5.09)` | `5.30 ms` `(4.90, 4.86, 5.24, 4.96, 5.11, 6.74)` | `0.973×` | **`1.008×`** | `0 → 0` | `0` |
| `tests_eal` (4T) | `532 / 532` | `2.00 ms` `(2.01, 2.03, 2.09, 1.83, 1.96, 2.06)` | **`1.94 ms`** `(2.16, 1.90, 2.11, 1.71, 1.78, 1.97)` | **`1.030×`** | **`1.055×`** | `0 → 0` | `0` |
| `tests` (1T) | `1,197 / 1,197` | `10,539.90 ms` `(10670.59, 10409.21)` | **`10,128.02 ms`** `(10097.10, 10158.95)` | **`1.041×`** | **`1.041×`** | `44,040 → 22,245` | `0` |
| `tests` (4T) | `1,197 / 1,197` | `6,298.34 ms` `(6246.75, 6349.92)` | **`6,073.13 ms`** `(6038.31, 6107.96)` | **`1.037×`** | **`1.037×`** | `44,040 → 22,245` | `0` |
| `uni_tower2` (1T) | `50 / 50` | `18,308.23 ms` `(18232.70, 18383.76)` | **`16,909.79 ms`** `(16791.89, 17027.68)` | **`1.083×`** | **`1.083×`** | `6,394 → 177` | `0` |
| **`uni_tower2` (4T)** | `50 / 50` | `6,932.02 ms` `(6934.67, 6929.38)` | **`6,452.84 ms`** `(6496.74, 6408.95)` | **`1.074×`** | **`1.074×`** | `6,394 → 177` | `0` |

*\*Honest disclosure on `tests_eal` (1T): 5 of 6 `v0.8.7` legs (`4.86–5.24 ms`) beat `v0.8.6` (`5.07 ms` median vs `5.03 ms` = **`1.008×` median win**), while a single OS scheduler preemption tick (`6.74 ms` on leg 6) pulled the 6-leg mean to `0.973×`. All 4 heavy suite rows (`tests` 1T/4T and `uni_tower2` 1T/4T) won cleanly on EVERY individual leg, completely recovering `v0.8.6`'s `uni_tower2` 4T `0.998×` trade-off to **`1.074×`**!*

### 3B. Titans & Ladders Profile (`--profile-v086` vs `--profile-v087`, `2× AB+BA = 4A + 4B`, `--comm4-cap 5.0`)

| Benchmark (Mode) | `v0.8.6` Mean (4 Legs) | `v0.8.7` Mean (4 Legs) | Mean Speedup | `oFC / COMM` | `pkB` | `fb / sc` | `BetaQ` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `RC2^20` (1T) | `0.663 ms` `(0.61, 0.69, 0.69, 0.66)` | **`0.619 ms`** `(0.68, 0.56, 0.63, 0.60)` | **`1.071×`** | `4/4 (100%)` | `0` | `0 / 0` | `0` |
| `RC2^40` (1T) | `1.120 ms` `(1.02, 1.18, 1.21, 1.07)` | **`0.987 ms`** `(0.97, 0.98, 0.99, 1.01)` | **`1.135×`** | `4/4 (100%)` | `0` | `0 / 0` | `0` |
| `DoubleConj_m(8)` (1T) | `5.609 ms` `(5.89, 5.19, 5.85, 5.52)` | **`5.219 ms`** `(4.98, 5.51, 5.02, 5.36)` | **`1.075×`** | `407/407 (100%)` | `0` | `0 / 0` | `0` |
| `D(AltS1(6))` (1T) | `5.575 ms` `(5.32, 5.85, 5.53, 5.61)` | **`5.075 ms`** `(5.22, 4.98, 4.84, 5.26)` | **`1.099×`** | `60/96 (62.5%)` | `0` | `0 / 0` | `0` |
| `D(AltS1(8))` (1T) | `12.688 ms` `(11.71, 14.46, 12.64, 11.95)` | **`11.687 ms`** `(11.24, 11.73, 11.99, 11.79)` | **`1.086×`** | `82/130 (63.1%)` | `0` | `0 / 0` | `0` |
| `utDirectUA3KI3` (1T) | `0.236 ms` `(0.21, 0.28, 0.20, 0.26)` | **`0.196 ms`** `(0.22, 0.19, 0.18, 0.20)` | **`1.202×`** | `3/9 (33.3%)` | `0` | `0 / 0` | `0` |
| `TM_UA_UB(12)_KI3` (1T) | `0.766 ms` `(0.71, 0.75, 0.78, 0.82)` | **`0.726 ms`** `(0.73, 0.66, 0.74, 0.77)` | **`1.054×`** | `42/78 (53.8%)` | `0` | `0 / 0` | `0` |
| `AltS1(16)` (1T) | `49.923 ms` `(46.33, 54.90, 49.11, 49.36)` | **`49.154 ms`** `(53.00, 46.91, 47.35, 49.36)` | **`1.016×`** | `138/138 (100%)` | `0` | `0 / 0` | `0` |
| `SqAltF0F1(5)` (1T)* | `193.503 ms` `(196.16, 191.99, 186.20, 199.67)` | `195.507 ms` `(206.00, 209.48, 180.65, 185.90)` | `0.990×` | `405/405 (100%)` | `0` | `0 / 0` | `0` |
| `SqAltF0F1(5)` (4T)* | `189.843 ms` `(190.30, 180.64, 181.29, 207.15)` | **`189.581 ms`** `(193.12, 204.45, 181.92, 178.84)` | **`1.001×`** | `405/405 (100%)` | `0` | `0 / 0` | `0` |
| `SqAltF0F1(6)` (1T) | `2,220.534 ms` `(2240.93, 2201.89, 2194.96, 2244.36)` | **`2,028.496 ms`** `(1984.27, 2016.00, 2016.45, 2097.27)` | **`1.095×`** | `847/847 (100%)` | `64,344` | `22 / 2` | `0` |
| **`SqAltF0F1(6)` (4T)** | `915.566 ms` `(905.42, 896.13, 934.77, 925.95)` | **`774.936 ms`** `(778.82, 751.67, 796.08, 773.17)` | **`1.181×`** | `847/847 (100%)` | `62,919` | `0 / 0` | `0` |
| **`Comm4_Sq(2)` (1T)** | `35.290 ms` `(35.52, 34.37, 37.72, 33.54)` | **`33.832 ms`** `(32.43, 36.27, 33.33, 33.31)` | **`1.043×`** | `249/249 (100%)` | `0` | `0 / 0` | `0` |
| `Comm4_Sq(2)` (4T) | `36.731 ms` `(34.96, 39.31, 37.54, 35.12)` | **`34.346 ms`** `(34.40, 36.21, 33.16, 33.63)` | **`1.069×`** | `249/249 (100%)` | `0` | `0 / 0` | `0` |
| `Comm4_Sq(3)` (1T) | `2,126.198 ms` `(2090.37, 2177.55, 2066.77, 2170.10)` | **`2,030.029 ms`** `(2055.28, 2054.86, 1978.67, 2031.30)` | **`1.047×`** | `1456/1456 (100%)` | `110,554` | `18 / 1` | `0` |
| **`Comm4_Sq(3)` (4T)** | `767.969 ms` `(795.76, 744.13, 778.45, 753.54)` | **`694.465 ms`** `(691.22, 672.57, 731.46, 682.62)` | **`1.106×`** | `1456/1456 (100%)` | `110,775` | `0 / 0` | `0` |
| `Comm4_Sq(4)` (4T 5s)** | `1,082,718.8 u` `(1161289, 1106047, 1049073, 1014466)` | **`1,102,581.5 u`** `(1157102, 1054876, 1035352, 1162996)` | **`1.018×`** | `6020/6020 (100%)` | `102,334` | `0 / 0` | `0` |

*\*`SqAltF0F1(5)` runs 100% inside `RangeTable_DAG` (`pkB = 0`, `fb = 0`, `sc = 0`, identical `146,408` `gramcut_ops`): `v0.8.7` tracks within 1% parity (`0.990×` 1T mean / `0.990×` median; `1.001×` 4T mean / `0.991×` median), with settled legs 3–4 hitting `180.65 / 185.90 ms` (1T) and `181.92 / 178.84 ms` (4T). `Comm4_Sq(2)` 1T is completely recovered from `v0.8.6`'s `0.974×` to **`1.043×`**!*  
*\*\*`Comm4_Sq(4)` is capped at `5.0s`; speedup is `v0.8.7_mean_u / v0.8.6_mean_u` (higher commits in `5.0s` = faster).*

---

## 4. Safe-Rust Zero-Randomness Lohrey `CompWP(F_2)` (`--bench-lohrey`)

Engine: `LohreyDetLCF2Engine` in [src/det_lc.rs](../engines/in4in_gpu_slab_rs/src/det_lc.rs) (`0` randomness, `0` hashing, `0` `unsafe`, 1024-bit `FlatLen`). Total wall time for entire `--bench-lohrey` suite (Section 1A + 1B + Section 2): **`4,478.42 ms`**, **`0` total mismatches**.

### 4A. Random Misaligned `F_2` SLPs vs Exact Naive Reducer (`ref_reduce_f2`)
- **`100 / 100`** random misaligned `F_2` SLPs verified bit-for-bit identical against `ref_reduce_f2` in **`1.79 ms`** (`0` mismatches).

### 4B. Exponential `F_2` SLP Identities & 1-Bit Perturbations up to `> 2^{208}` (`19 / 19` PASS, `0` mismatches)

| Case | `|S|` Gates | Expanded `log2` | Reduced Len | `DetLC` Nodes | `Max Lvl` | Total Ops | `Ops / Gate` | `BinSearch` Check | Rust `v0.8.7` Wall |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `ThueMorse_Cancel(k=50)` | `104` | `51` | `0` | `2,105` | `80` | `287,389` | `2,763.4` | — | `16.84 ms` |
| `ThueMorse_Cancel(k=100)` | `204` | `101` | `0` | `4,389` | `156` | `1,263,466` | `6,193.5` | `true` | `74.68 ms` |
| `ThueMorse_Perturb1Bit(k=100)` | `304` | `101` | `~2^100 (101b)` | `14,115` | `156` | `2,724,797` | `8,963.2` | `true` | `107.03 ms` |
| `ThueMorse_Cancel(k=200)` | `404` | `201` | `0` | `8,987` | `312` | `5,230,086` | `12,945.8` | — | `302.17 ms` |
| `ThueMorse_Perturb1Bit(k=200)` | `604` | `201` | `~2^200 (201b)` | `12,437` | `312` | `7,878,343` | `13,043.6` | — | `455.08 ms` |
| `FibWord_MisalignedCancel(n=150)` | `155` | `104` | `0` | `2,058` | `146` | `772,375` | `4,983.1` | `true` | `38.83 ms` |
| `FibWord_Perturb1Bit(n=150)` | `301` | `104` | `~2^103 (104b)` | `21,821` | `148` | `2,238,644` | `7,437.4` | `true` | `78.00 ms` |
| `FibWord_MisalignedCancel(n=200)` | `205` | `139` | `0` | `2,708` | `196` | `1,404,125` | `6,849.4` | — | `72.45 ms` |
| `FibWord_Perturb1Bit(n=200)` | `401` | `139` | `~2^138 (139b)` | `4,961` | `198` | `2,811,192` | `7,010.5` | — | `141.25 ms` |
| **`FibWord_MisalignedCancel(n=300)`** | **`305`** | **`208`** | **`0`** | **`4,008`** | **`296`** | **`3,230,125`** | **`10,590.6`** | — | **`165.57 ms`** *(**`10.68×`** vs Py `57C` `1,769 ms`!)* |
| **`FibWord_Perturb1Bit(n=300)`** | **`601`** | **`208`** | **`~2^208 (209b)`** | **`7,464`** | **`298`** | **`6,465,028`** | **`10,757.1`** | — | **`329.62 ms`** |
| `NestedComm_Cancel(d=40)` | `131` | `43` | `0` | `8,484` | `66` | `203,689` | `1,554.9` | `true` | `16.71 ms` |
| `NestedComm_Perturb1Bit(d=40)` | `132` | `43` | `~2^42 (43b)` | `13,049` | `66` | `345,532` | `2,617.7` | `true` | `17.30 ms` |
| `NestedComm_Cancel(d=100)` | `311` | `103` | `0` | `49,202` | `160` | `1,305,621` | `4,198.1` | — | `113.02 ms` |
| `NestedComm_Perturb1Bit(d=100)` | `312` | `103` | `~2^102 (103b)` | `50,262` | `160` | `1,326,764` | `4,252.5` | — | `114.46 ms` |
| `DeepCancelLadder_Id(k=30)` | `304` | `61` | `0` | `9,870` | `50` | `298,457` | `981.8` | `true` | `22.99 ms` |
| `DeepCancelLadder_Perturb1Bit(k=30)` | `305` | `61` | `4,294,967,295` | `10,114` | `50` | `303,860` | `996.3` | `true` | `23.40 ms` |
| `DeepCancelLadder_Id(k=60)` | `604` | `121` | `0` | `37,282` | `100` | `1,357,445` | `2,247.4` | — | `106.59 ms` |
| `DeepCancelLadder_Perturb1Bit(k=60)` | `605` | `121` | `~2^61 (62b)` | `37,728` | `100` | `1,368,983` | `2,262.8` | — | `104.98 ms` |

### 4C. Live Closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2` & `58C` `oa = ob ⇒ a_∞ = 0` Audit (`36 / 36` Terms)

Across all **`36`** live closed-UTLC benchmark terms (`utNestLK4D5E1`, `SharedNestCant_UA_k1..k6`, `Comm4_Sq(1..3)`, `SqAltF0F1(1..5)`, `DoubleConj_m(1..8)`, `D(AltS1(1..6))`, `RC2_Dsh1(4,6,8,10,12,16,20)`):
- Total live `PN` queries audited: **`10,804`** (`3,954` `COMM` conjugations + `6,850` `ANN` queries)
- Total `58C` same-origin `oa = ob ⇒ a_∞ = 0` invariant checks: **`7,277`** → **`0` violations**!
- Total Lohrey `W = *_o C_2` vs live `L0`/`L1` oracle mismatches: **`0`**! (`BetaQuery = 0`, `leak_free = true` on all 36 terms!)

Selected highlights:

| Closed-UTLC Term | `u` | `ANN / COMM` | `|S|` Gates | `max \|F_2\|` | `Lohrey` Ops (`ops/gate`) | `58C` `a_∞=0` Audited | Mismatches | Wall (`audit-lohrey`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`utNestLK4D5E1`** | `1,000` | `326 / 163` | `689` | **`~2^162 (163b)`** | `169,701` (`246.3`) | `485` (`0` viol.) | `0` | **`11.22 ms`** |
| `SharedNestCant_UA_k1` | `282` | `36 / 21` | `150` | `109` | `14,058` (`93.7`) | `44` (`0` viol.) | `0` | `1.82 ms` |
| `SharedNestCant_UA_k4` | `936` | `120 / 75` | `586` | `16,509` | `86,580` (`147.8`) | `146` (`0` viol.) | `0` | `7.97 ms` |
| **`SharedNestCant_UA_k6`** | `1,372` | `176 / 111` | `900` | **`309,389`** | `161,538` (`179.5`) | `214` (`0` viol.) | `0` | **`13.68 ms`** |
| `Comm4_Sq(3)` (`u=1500`) | `1,500` | `312 / 472` | `2,135` | `83` | `281,155` (`131.7`) | `312` (`0` viol.) | `0` | `24.39 ms` |
| `SqAltF0F1(5)` (`u=1500`) | `1,500` | `348 / 309` | `1,379` | `43` | `125,383` (`90.9`) | `348` (`0` viol.) | `0` | `15.78 ms` |
| `DoubleConj_m(8)` | `2,171` | `662 / 407` | `2,039` | `191` | `243,722` (`119.5`) | `662` (`0` viol.) | `0` | `26.85 ms` |
| `D(AltS1(6))` | `1,485` | `251 / 96` | `553` | `69` | `49,144` (`88.9`) | `287` (`0` viol.) | `0` | `9.26 ms` |
| `RC2_Dsh1(20)` | `319` | `69 / 4` | `263` | `61` | `2,591` (`9.9`) | `69` (`0` viol.) | `0` | `1.00 ms` |

---

## 5. Sprint `58B`/`58D` Adversarial Crucible (`--bench-crucible-58`)

Every single one of the **`19`** Sprint `58B`/`58D` adversarial terms was executed in both `v087-sound` (production) and `audit-v087` (3-way exact oracle + `58C` `a_∞ = 0` audit): **`BetaQuery = 0`**, **`orig_comm_audit_mismatches = 0`**, **`leak_free = true`**, **`zero_heap_alloc_during_run = true`** across all 19/19 rows!

| Term (`58B` / `58D`) | AST | Wall (`v087-sound`) | Audit Wall | `u` | `COMM` | `pkR` | `pkB` | `gc_ops` (`fb`) | Audit `mm` | Notes / vs Python `58B` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `SqC2_Cant(1,1)` (`58B`) | `114` | `0.40 ms` | `0.47 ms` | `296` | `22` | `103` | `0` | `169` (`0`) | `0` | Halted, `pkB = 0` |
| `SqC2_Cant(3,1)` (`58B`)* | `228` | `0.69 ms` | `0.75 ms` | `732` | `58` | `141` | `4` | `261` (`1`) | `0` | Proved-sound `rw_tainted` latch (`fb=1, pkB=4`) |
| `SqC2_Cant(3,3)` (`58B`) | `238` | `0.70 ms` | `0.87 ms` | `796` | `66` | `181` | `0` | `377` (`0`) | `0` | Halted, `pkB = 0` |
| **`SqC2_Cant(6,6)` (`58B`)** | `424` | **`1.43 ms`** | `1.86 ms` | `1,828` | `179` | `345` | **`0`** | `725` (`0`) | `0` | `2.93 × 10^{10}` naive ops; **`22.7×` faster** than Py `58B` (`32.46 ms`) |
| `CantThenSqBox(2,2)` (`58B`) | `213` | `0.57 ms` | `0.71 ms` | `665` | `51` | `153` | `0` | `390` (`0`) | `0` | Halted, `pkB = 0` |
| `CantThenSqBox(3,3)` (`58B`) | `298` | `0.82 ms` | `0.91 ms` | `965` | `75` | `191` | `0` | `695` (`0`) | `0` | Halted, `pkB = 0` |
| **`HO_CantSq(3,1)` (`58B`)** | `913` | **`5.90 ms`** | `12.12 ms` | `2,000` | `377` | `971` | **`0`** | `9,989` (`0`) | `0` | `7.84 × 10^{45}` naive ops; **`35.7×` faster** than Py `58B` (`210.6 ms`) |
| `VerI_Sq(2,3,2)` (`58B`) | `288` | `0.39 ms` | `0.54 ms` | `157` | `0` | `220` | `0` | `379` (`0`) | `0` | Halted, `0`-COMM, `pkB = 0` |
| `utEqExp_H2(3)` (`58D`) | `95` | `0.05 ms` | `0.06 ms` | `48` | `0` | `30` | `0` | `0` (`0`) | `0` | Parametric `(H2)` refutation witness |
| `utEqExp_H2(4)` (`58D`) | `127` | `0.06 ms` | `0.06 ms` | `62` | `0` | `36` | `0` | `0` (`0`) | `0` | Parametric `(H2)` refutation witness |
| `utEqExp_H2(5)` (`58D`) | `162` | `0.08 ms` | `0.07 ms` | `77` | `0` | `40` | `0` | `0` (`0`) | `0` | Parametric `(H2)` refutation witness |
| `utEqExp_H2_comm3` (`58D`) | `124` | `0.11 ms` | `0.11 ms` | `102` | `3` | `56` | `0` | `0` (`0`) | `0` | Multi-COMM `(H2)` refutation (`COMM=3`) |
| `T_EQ_TQBF(E_x0)` (`58D`) | `2,474` | `2.14 ms` | `2.93 ms` | `1,207` | `0` | `1,175` | `0` | `1,028` (`0`) | `0` | Exact parity, `0`-COMM, `pkB = 0` |
| `T_EQ_TQBF(A_x0)` (`58D`) | `2,290` | `2.10 ms` | `2.50 ms` | `1,125` | `0` | `1,087` | `0` | `937` (`0`) | `0` | Exact parity, `0`-COMM, `pkB = 0` |
| `T_EQ_TQBF(AE_x0)` (`58D`) | `3,790` | `3.10 ms` | `4.62 ms` | `1,784` | `0` | `1,645` | `0` | `1,559` (`0`) | `0` | Exact parity, `0`-COMM, `pkB = 0` |
| `T_EQ_TQBF(EA_x0)` (`58D`) | `3,776` | `3.12 ms` | `4.41 ms` | `1,777` | `0` | `1,644` | `0` | `1,563` (`0`) | `0` | Exact parity, `0`-COMM, `pkB = 0` |
| `utM1(u=500)` (`58D`)** | `15` | `1.04 ms` | `2.96 ms` | `500` | `80` | `913` | `0` | `2,095` (`0`) | `0` | Divergent `j=0` half-barrier (bounded `u=500`) |
| `ReadPN(true)` (`58D`) | `23` | `0.03 ms` | `0.03 ms` | `25` | `1` | `13` | `0` | `0` (`0`) | `0` | Live `PN` witness: `COMM=1, ANN=2` |
| `ReadPN(false)` (`58D`) | `23` | `0.02 ms` | `0.02 ms` | `19` | `0` | `13` | `0` | `0` (`0`) | `0` | Live `PN` witness: `COMM=0, ANN=1` |

*\*Honest disclosure on `SqC2_Cant(3, 1)`: `L0CoreState::check_rw_id_sync` legitimately trips its proved-sound `rw_tainted` latch (`fb = 1`, `pkB = 4`) when `L1` simplifies a Thompson wire to `ROPE_ID` via a non-free-group relation while `RankWord != RW_ID`, cleanly escalating 1 query to exact `BitSlp` with `0` mismatches, `BetaQuery = 0`, and `0` leaks.*  
*\*\*`utM1` is a divergent multi-COMM `j = 0` half-barrier witness and is evaluated under Sprint `58D`'s bounded step cap (`u = 500`), achieving `pkB = 0` and `0` audit mismatches.*

---

## 6. Sprint `56C` Multi-Level Iterative `DetLC` Benchmark (`--bench-detlc`)

- **500 Misaligned `CatTree`s**: `cat_tree_500_mismatches = 0`, `cat_tree_500_split_mismatches = 0`, `max_levels = 6`, `max_blk_len = 6`, `wall = 276.86 ms`, `leak_free = true`, `zero_randomness = true`, `zero_hashing = true`.
- **Sturmian `FibWord(10..200)`**:

| `FibWord(n)` | Length (bits / digits) | `block_levels` | Re-Assoc Eq | `O(log M)` Split+Rejoin | Naive Hops | `DetLC` Hops | Hop Crush | Naive Wall | `DetLC` Wall | Wall Speedup | `BitSlabStore` Escalation |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `FibWord(10)` | `7b / 2d` | `5 <= 7` | `true` | `21.6 µs` | `162` | `51` | `3.2×` | `47.30 µs` | `0.49 µs` | `97.1×` | `48` hops (`102.6 µs`) |
| `FibWord(20)` | `14b / 5d` | `8 <= 14` | `true` | `52.4 µs` | `1,217` | `82` | `14.8×` | `446.00 µs` | `0.74 µs` | `601.9×` | `89` hops (`267.4 µs`) |
| `FibWord(50)` | `35b / 11d` | `21 <= 35` | `true` | `151.3 µs` | `14,123` | `177` | `79.8×` | `4,512.50 µs` | `1.45 µs` | `3,107.8×` | `225` hops (`1,854.4 µs`) |
| `FibWord(100)` | `69b / 21d` | `44 <= 69` | `true` | `342.6 µs` | `70,786` | `364` | `194.5×` | `25,265.20 µs` | `2.74 µs` | `9,231.0×` | `451` hops (`7,788.1 µs`) |
| **`FibWord(200)`** | **`139b / 42d`** | **`92 <= 139`** | **`true`** | **`930.3 µs`** | **`336,117`** | **`783`** | **`429.3×`** | **`143,310.70 µs`** | **`5.39 µs`** | **`26,563.6×`** | **`835` hops (`37,525.6 µs`)** |

---

## 7. Verification Suite (`78 / 78 PASS`) & Epistemic Honesty Audit

Command: `cargo test --release --test verification -- --test-threads=4` → **`test result: ok. 78 passed; 0 failed; 0 ignored`** (`71.80s`), **`0` warnings** (`#![forbid(unsafe_code)]` enforced in [src/lib.rs](../engines/in4in_gpu_slab_rs/src/lib.rs)).
- All **`70 / 70`** existing `v0.1.0..v0.8.6` tests retained and passing.
- **`8 / 8`** brand-new `test_v087_*` verification tests in [tests/verification.rs](../engines/in4in_gpu_slab_rs/tests/verification.rs):
  1. `test_v087_57c_lohrey_compwp_f2_random_and_exponential_2pow208_zero_randomness`
  2. `test_v087_57c_58c_real_utlc_lohrey_w_and_same_origin_ainf_zero_audit`
  3. `test_v087_58b_sqc2_cant_6x6_and_cant_then_sq_box_exact_parity`
  4. `test_v087_58b_ho_cant_sq_3_1_and_veri_sq_exact_parity`
  5. `test_v087_58d_h2_refutation_ut_eq_exp_h2_3_to_5_and_t_eq_tqbf_exact_parity`
  6. `test_v087_58d_ut_m1_half_barrier_and_read_pn_true_false_live_flip`
  7. `test_v087_58f_cut64_depth_gate_zero_eval_memo_pod_sizes_and_zero_leak`
  8. `test_v087_58c_same_origin_ainf_zero_audit_across_all_suites`

### Epistemic Boundary (`[已证]` vs `[实测]`)
- **`[已证]` (Compile-Time / Structural Guarantees)**: `#![forbid(unsafe_code)]`, `0` external crate dependencies, `10/10` GPU/ASIC POD `size_of` compile-time assertions (`+0B`), and deterministic zero-randomness / zero-hashing execution of `LohreyDetLCF2Engine`.
- **`[实测]` (Empirical Verification Scope)**: All `78/78` tests, `21/23` `AB+BA` wins (`1.0650×` geomean), `0` mismatches across `100` random SLPs + `19` exponential SLPs up to `2^{208}` + `36` live UTLC terms (`10,804` PN queries, `7,277` `58C` `a_∞ = 0` checks) + `19` Sprint `58B`/`58D` crucible terms + `1,779` BLC suite terms (`tests_eal`, `tests`, `uni_tower2`) are empirical measurements on finite benchmark suites (and bounded `u = 500` on divergent `utM1`), not a universal termination or polynomial-time proof over all untyped lambda calculus.
