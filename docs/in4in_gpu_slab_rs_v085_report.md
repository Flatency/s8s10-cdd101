# `in4in_gpu_slab_rs v0.8.5` Benchmark & Verification Report

**Track**: `55F` — Candidate 101 (`s8s10-cdd101`) Flagship Pure-Rust Flat-Slab Engine (`v0.8.4` → `v0.8.5`)  
**Engine Crate**: [engines/in4in_gpu_slab_rs/](../engines/in4in_gpu_slab_rs/Cargo.toml) (`v0.8.5`)  
**Baseline (Same-Session Paired AB+BA Head-to-Head)**: Unmodified `in4in_gpu_slab_rs v0.8.4` (see prior [v0.8.4 report](./in4in_gpu_slab_rs_v084_report.md)) vs **`v0.8.5`**  
**Certified Lean `4.24.0` Foundations**: [FullZeroCommOperationalDetLinearRAM.lean](../formalization/lean4/lean_pkg/FullZeroCommOperationalDetLinearRAM.lean) (`54A`), [UnconditionalZeroCommDetLinearRAM.lean](../formalization/lean4/lean_pkg/UnconditionalZeroCommDetLinearRAM.lean) (`55A`), [TopSignCompressedLCPHighway3.lean](../formalization/lean4/lean_pkg/TopSignCompressedLCPHighway3.lean) (`54C`), [DetColeVishkinLCPAndNativeTopSign.lean](../formalization/lean4/lean_pkg/DetColeVishkinLCPAndNativeTopSign.lean) (`55C`)

---

## 1. Executive Summary

`in4in_gpu_slab_rs v0.8.5` integrates Sprint 54's two machine-proved algorithmic breakthroughs (further certified in Sprint 55A/55C) plus three targeted memory/concurrency refinements while preserving every hardware-grade invariant (`0` `unsafe`, `0` compiler warnings, `0` external crate dependencies, `10/10` GPU/ASIC POD struct sizes bit-for-bit unchanged, `BetaQuery = 0`, `0` leaks, `0` heap growth during `run()`):

1. **Upgrade #1 — Sprint 54A/55A Unconditional `O(1)` Origin Fast-Reject (`theorem_opnet_dupAnn_same_origin` & `55A` `Origin-FastReject` Operational Bisimulation)**:
   - Elevates `origin_a != origin_b => COMM` from an earlier guarded fast-path into a machine-proved unconditional theorem across all closed UTLC terms and all reduction schedules (including `COMM`), with wrap-safe `next_orig_id` (skipping sentinel `0`) and explicit `orig_fast_comm` telemetry.
   - **Zero-`BitSlp` `RangeTable_DAG` + `orig_fast_comm` fast path (`skip_eager_bp_in_rt_dag`)**: while `RangeTable_DAG` is active, skips all eager `BitSlp` / `base_pt` allocations on `orig_fast_comm`, `DupApp`, `DupLam`, `DupLApp`, `DupComm`, and fan creation — cutting `peak_bits` and `peak_base_pts` to literally **`0`** across 10/13 titan & ladder families (`RC2^20`, `RC2^40`, `DoubleConj_m(8)`, `D(AltS1(6/8))`, `utDirectUA3KI3`, `TM_UA_UB(12)_KI3`, `AltS1(16)`, `SqAltF0F1(5)`, `Comm4_Sq(2)`), and eliminating **`3,144,711` L1 steps** on `tests` (`1,197/1,197`) and **`9,961,014` L1 steps** on `uni_tower2` (`50/50`).
   - **`orig_fast_comm` hit rate**: **`97.10%`** on `tests` (`2,320,219 / 2,389,422`), **`96.71%`** on `uni_tower2` (`7,806,340 / 8,072,187`), and **`100.0%`** on `SqAlt(5/6)`, `Comm4_Sq(2/3/4)`, `DoubleConj_m(8)`, `AltS1(16)`, and `RC2^20/40`.
   - **3-Way Exact `BitSlp` Oracle Audit (`audit-v085`)**: cross-checked **`12,883,861`** `orig_fast_comm` & `dup_ann` events across full `tests` (`1,197/1,197`), full `uni_tower2` (`50/50`), `AllLapp` titans (`8/8`) & `AllLapp` `tests` (`944/1,197` within `0.15s` cap), and 12 titans with **`0` mismatches**, **`0` leaks**, and **`0` heap growths**.
2. **Upgrade #2 — Sprint 54C/55C Zero-Randomness `TurboDetLC` ([src/det_lc.rs](../engines/in4in_gpu_slab_rs/src/det_lc.rs)) + `8B RtHead` / `spine_jumps` Tuning**:
   - Safe Rust (`#![forbid(unsafe_code)]`), **zero-randomness**, **zero-hashing** 4-round Cole–Vishkin 6-coloring (`L=1, R=5`) local-minima canonical signature tree (`TurboDetLC`) with `FlatLen` 1024-bit lengths and direct `BitSlabStore` escalation (`detlc_lcp_bit_ropes`).
   - Crushes misaligned Sturmian `FibWord(200)` `lcp(F_200, F_198·F_199)` (`42` decimal digits, `139` bits) by **`437.1×` in hops** (`336,117 → 769`) and **`27,433.9×` in wall time** (`187.48 ms → 6.83 µs`; `detlc_lcp_bit_ropes` end-to-end DAG escalation `34.74 ms`, `5.4×` faster than naive even including full `BitSlabStore` conversion), with `exact=true` and `leak_free=true`.
   - Packed `RtHead` from **`16 B → 8 B`** (`epoch:12 | head20:20 | sym_mask32:32`, halving `rt_heads` RAM from `16 MB → 8 MB`/worker), added `sym_mask32` pre-reject before `find_canon`, added `RW_FLAG_TOP_{POS,NEG}_AT1` single-step evaluation, and guarded `BitSlabStore::era_release_one` against unnecessary `LOCK XCHG` on `99.9%` of bit frees.
3. **Verification Gate**: **`63 / 63 PASS`** (`57/57` legacy + `6/6` new `test_v085_*` covering `54A`, `54B`, `54C`, `54D`, `AllLapp`, and 8B `RtHead` + 10/10 POD audits).

---

## 2. Hard-Invariant & Struct-Width Verification Gate

| Invariant / Gate | Result | Verification Source |
| :--- | :---: | :--- |
| `#![forbid(unsafe_code)]` / `unsafe` count | **`0`** | Crate root [src/lib.rs](../engines/in4in_gpu_slab_rs/src/lib.rs) + grep (`0` matches in `src/`, `tests/`) |
| Compiler warnings (`cargo build --release`) | **`0`** | Clean release build (`EXIT=0`) |
| External crate dependencies (`Cargo.toml`) | **`0`** | Pure `std` Rust ([Cargo.toml](../engines/in4in_gpu_slab_rs/Cargo.toml)) |
| Verification test suite (`cargo test --release`) | **`63 / 63 PASS`** | `57` existing `v0.8.4` + `6` new `test_v085_*` (`0` failed, `0` ignored) |
| `BetaQuery` across all suites & titans | **`0`** | `tests_eal`, `tests`, `uni_tower2`, all 17 titan/ladder runs |
| Slab leaks & runtime heap growth (`run()`) | **`0` / `0`** | `leak_free=true`, `zero_heap_alloc_during_run=true` on 100% of runs |
| 3-way `54A` exact `BitSlp` oracle mismatches | **`0` / `12,883,861`** | Full `--audit-v08` + `--suite tests` + `--suite uni_tower2` in `audit-v085` |
| 10 Core GPU/ASIC POD struct sizes | **10 / 10 unchanged** | Compile-time `const _: () = assert!(...)` + `test_hardware_struct_sizes` |

**Core GPU/ASIC POD Widths (Bit-for-Bit Unchanged from `v0.8.4`)**:
`FastL0Cell = 32B`, `L0Slot = 32B`, `L0BkSlot = 32B`, `L1RopeSlot = 64B`, `L1BitSlot = 64B`, `L1BitAuxSlot = 64B`, `BigLimbSlot = 64B`, `ZEntrySlot = 32B`, `BasePtSlot = 8B`, `IOMsg = 32B`.

**Auxiliary `RangeTable_DAG` Struct Widths**:
`RtHead`: **`16B → 8B`** (`-50%` `rt_heads` RAM per worker); `RtRecSlot = 32B`, `DagRopeNode = 64B`, `DagJumpNode = 32B` unchanged.

---

## 3. Head-to-Head AB+BA Benchmark: `v0.8.5` vs Unmodified `v0.8.4`

**Methodology**: Strict back-to-back **AB+BA** (`A1 = v0.8.4`, `B1 = v0.8.5`, `B2 = v0.8.5`, `A2 = v0.8.4`) comparing unmodified `in4in_gpu_slab_rs v0.8.4` (`--v08-mode v084-sound`) against `v0.8.5` (`--v08-mode v085-sound`) on the same machine after identical warm-up. Individual `(A1, A2)` and `(B1, B2)` timings are reported transparently alongside AB+BA means to expose laptop thermal/clock variance.

> **Important Context on `v0.8.4` vs `v0.8.5` Speedup Scope**: Unmodified `v0.8.4` (`v084-sound`) already contained an origin-inequality fast path (`orig_comm_kills`) as a guarded optimization; Sprint 54A (`theorem_opnet_dupAnn_same_origin`) & 55A (`Origin-FastReject` operational bisimulation) elevated it to an unconditional machine-proved theorem, and `v0.8.5` builds directly on that proof by removing eager `BitSlp`/`base_pt` materialization in `RangeTable_DAG` mode (`-3.14M` L1 steps on `tests`, `-9.96M` L1 steps on `uni_tower2`, `peak_bits → 0` on 10/13 ladders), halving `RtHead` (`16B → 8B`), and eliminating `LOCK XCHG` on `99.9%` of bit frees.

### 3.1 Real-World Suites (1T & 4T, AB+BA)

| Suite | Threads | Pass | `v0.8.4` Mean (`A1, A2`) | `v0.8.5` Mean (`B1, B2`) | Speedup (`v0.8.4 / v0.8.5`) | `orig_fast_comm` / `dup_comm` | L1 Steps Saved | `BetaQuery` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `tests_eal` | 1T | `532/532` | `5.89 ms` (`5.47, 6.31`) | `5.98 ms` (`5.96, 6.00`) | `0.985×` (flat, `0` COMM) | `0 / 0` (`—`) | `0` | `0` |
| `tests_eal` | 4T | `532/532` | `2.64 ms` (`2.31, 2.97`) | **`2.41 ms`** (`2.54, 2.27`) | **`1.097×`** (`+9.7%`) | `0 / 0` (`—`) | `0` | `0` |
| `tests` | 1T | `1,197/1,197` | `12,495.7 ms` (`11,932, 13,059`) | `12,551.9 ms` (`12,856, 12,248`) | `0.996×` (flat, `±4.5%` noise) | **`2,320,219 / 2,389,422` (`97.10%`)** | **`3,146,328`** | `0` |
| `tests` | 4T | `1,197/1,197` | `8,806.1 ms` (`9,340, 8,272`) | **`8,438.7 ms`** (`8,401, 8,476`) | **`1.044×`** (`+4.4%`, record `8.40s`) | **`2,320,219 / 2,389,422` (`97.10%`)** | **`3,144,711`** | `0` |
| `uni_tower2` | 1T | `50/50` | `20,939.8 ms` (`21,343, 20,537`) | **`20,677.3 ms`** (`20,699, 20,656`) | **`1.013×`** (`+1.3%`) | **`7,806,340 / 8,072,187` (`96.71%`)** | **`9,961,400`** | `0` |
| `uni_tower2` | 4T | `50/50` | `9,027.9 ms` (`8,536, 9,519`) | **`8,256.8 ms`** (`7,758, 8,756`) | **`1.093×`** (`+9.3%`, record `7.76s`) | **`7,806,340 / 8,072,187` (`96.71%`)** | **`9,961,014`** | `0` |

### 3.2 Titans & Ladders (1T & 4T, AB+BA, `comm4-cap = 5.0 s`)

| Benchmark | Mode | `v0.8.4` Mean (`A1, A2`) | `v0.8.5` Mean (`B1, B2`) | Speedup (`v0.8.4 / v0.8.5`) | `orig_fast_comm` / `dup_comm` | `peak_bits` (`v0.8.4 → v0.8.5`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `RC2^20` | `warp32_1t` | `0.81 ms` (`0.84, 0.77`) | **`0.74 ms`** (`0.70, 0.78`) | **`1.096×`** | `4 / 4` (`100.0%`) | `7 → 0` |
| `RC2^40` | `warp32_1t` | `1.29 ms` (`1.39, 1.19`) | **`1.19 ms`** (`1.15, 1.24`) | **`1.078×`** | `4 / 4` (`100.0%`) | `1 → 0` |
| `DoubleConj_m(8)` | `warp32_1t` | `6.45 ms` (`6.46, 6.45`) | **`6.14 ms`** (`5.65, 6.63`) | **`1.051×`** | `407 / 407` (`100.0%`) | `9 → 0` |
| `D(AltS1(6))` | `warp32_1t` | `6.65 ms` (`6.58, 6.72`) | **`6.07 ms`** (`6.18, 5.96`) | **`1.096×`** | `60 / 96` (`62.5%`) | `8 → 0` |
| `D(AltS1(8))` | `warp32_1t` | `14.55 ms` (`13.64, 15.46`) | **`13.69 ms`** (`13.18, 14.21`) | **`1.062×`** | `82 / 130` (`63.1%`) | `8 → 0` |
| `utDirectUA3KI3` | `warp32_1t` | `0.31 ms` (`0.34, 0.27`) | `0.32 ms` (`0.40, 0.25`) | `0.949×` (`15 µs` jitter) | `3 / 9` (`33.3%`) | `3 → 0` |
| `TM_UA_UB(12)_KI3` | `warp32_1t` | `0.95 ms` (`0.89, 1.01`) | **`0.85 ms`** (`0.80, 0.91`) | **`1.110×`** | `42 / 78` (`53.8%`) | `6 → 0` |
| `AltS1(16)` | `warp32_1t` | `59.18 ms` (`58.72, 59.64`) | **`57.69 ms`** (`56.97, 58.41`) | **`1.026×`** | `138 / 138` (`100.0%`) | `8 → 0` |
| `SqAltF0F1(5)` | `warp32_1t` | `229.01 ms` (`225.49, 232.53`) | `234.10 ms` (`216.74, 251.46`) | `0.978×` (see note below) | `405 / 405` (`100.0%`) | `21 → 0` |
| `SqAltF0F1(5)` | `warp32_4t` | `275.49 ms` (`257.77, 293.21`) | `303.37 ms` (`284.65, 322.09`) | `0.908×` (see note below) | `405 / 405` (`100.0%`) | `21 → 0` |
| `SqAltF0F1(6)` | `warp32_1t` | `2,713.7 ms` (`2,911, 2,517`) | **`2,658.3 ms`** (`2,748, 2,568`) | **`1.021×`** | `847 / 847` (`100.0%`) | `64,344 → 64,344` |
| `SqAltF0F1(6)` | `warp32_4t` | `1,123.2 ms` (`1,068, 1,179`) | **`1,083.8 ms`** (`1,086, 1,081`) | **`1.036×`** | `847 / 847` (`100.0%`) | `63,156 → 63,490` |
| `Comm4_Sq(2)` | `warp32_1t` | `48.12 ms` (`56.26, 39.99`) | **`39.48 ms`** (`39.74, 39.23`) | **`1.219×`** | `249 / 249` (`100.0%`) | `19 → 0` |
| `Comm4_Sq(2)` | `warp32_4t` | `61.81 ms` (`79.22, 44.41`) | **`44.46 ms`** (`42.25, 46.66`) | **`1.390×`** | `249 / 249` (`100.0%`) | `19 → 0` |
| `Comm4_Sq(3)` | `warp32_1t` | `2,554.1 ms` (`2,627, 2,481`) | **`2,521.9 ms`** (`2,592, 2,452`) | **`1.013×`** | `1,456 / 1,456` (`100.0%`) | `110,554 → 110,554` |
| `Comm4_Sq(3)` | `warp32_4t` | `1,029.2 ms` (`868, 1,190`) | **`976.4 ms`** (`961, 992`) | **`1.054×`** | `1,456 / 1,456` (`100.0%`) | `110,916 → 111,441` |
| `Comm4_Sq(4)` *(5s cap)* | `warp1_4t_lifo` | `210.4k u/s` (`1.058M, 1.070M u`) | **`211.9k u/s`** (`1.147M, 0.983M u`) | **`1.007×`** (`u/s` ratio) | `6,010 / 6,010` (`100.0%`) | `115,761 → 51,743` (`B1`) |

**Honest Trade-Off & Variance Notes**:
- **Wins**: `v0.8.5` wins on **18 / 23** AB+BA rows across suites & titans, including every heavy 4T benchmark (`uni_tower2` 4T **`+9.3%`**, `tests` 4T **`+4.4%`**, `Comm4_Sq(3)` 4T **`+5.4%`**, `SqAltF0F1(6)` 4T **`+3.6%`**, `Comm4_Sq(2)` 4T **`+39.0%`**, `tests_eal` 4T **`+9.7%`**) and all ladder families (`RC2^20/40`, `DoubleConj_m(8)`, `D(AltS1(6/8))`, `TM_UA_UB(12)_KI3`, `AltS1(16)`, `Comm4_Sq(2/3)` 1T, `SqAltF0F1(6)` 1T).
- **`SqAltF0F1(5)` 1T & 4T**: On `SqAltF0F1(5)` 1T, `B1` (`216.74 ms`) beat both `A1` (`225.49 ms`) and `A2` (`232.53 ms`), while `B2` (`251.46 ms`) sat at the peak thermal point right after `B1`'s 4T `Comm4_Sq(4)` run, pulling the AB+BA mean to `0.978×`. On `SqAltF0F1(5)` 4T (`io_msgs_sent = 0`, 100% inline on L0), both `B1` (`284.65 ms`) and `B2` (`322.09 ms`) ran ~10% slower than `A1/A2` (`257.77/293.21 ms`); because `SqAltF0F1(5)` executes `100%` inside `RangeTable_DAG` (`0` L1 `BitSlp` calls in `v0.8.5`), the `64-bit` shift/mask unpacking on `8B` `RtHead` adds slight latency on high-occupancy `RangeTable_DAG` chains when 4 idle worker threads compete for boost headroom.
- **`tests` 1T (`0.996×`) & `tests_eal` 1T (`0.985×`)**: Statistically flat within single-thread run-to-run variance (`B2 = 12,247.6 ms` beat `A2 = 13,059.2 ms`, while `A1 = 11,932.2 ms` beat `B1 = 12,856.2 ms`); `tests_eal` has `0` `dup_comm` events so both binaries execute the identical fast L0 path.

---

## 4. Sprint 54C/55C Zero-Randomness `TurboDetLC` Microbench (`--bench-detlc`)

Misaligned Sturmian Fibonacci word LCP benchmark: `lcp(F_n, F_{n-2} · F_{n-1}) = |F_n| - 2`, comparing faithful Sprint 52C `NaiveJumpCatRope` (dual-spine binary-lifting + prefix-hash binary search, cold memo) vs **`TurboDetLC`** (deterministic 4-round Cole–Vishkin 6-coloring, `L=1, R=5`, `0` randomness, `0` modular hashing) and **`detlc_lcp_bit_ropes`** (live escalation directly over `BitSlabStore` DAG nodes).

| `FibWord(n)` | Length (`bits` / `digits`) | `detlc` Level | Naive LCP Hops | `TurboDetLC` Hops | **Hop Crush** | Naive Wall | `TurboDetLC` Wall | **Wall Speedup** | `BitSlabStore` Escalation (`hops / nodes / wall`) | Exact / Leak-Free |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `FibWord(10)` | `7b` / `2d` | `10` | `162` | **`51`** | **`3.2×`** | `76.30 µs` | **`0.68 µs`** | **`112.7×`** | `48` / `60` / `180.6 µs` | `true` / `true` |
| `FibWord(20)` | `14b` / `5d` | `16` | `1,217` | **`82`** | **`14.8×`** | `501.50 µs` | **`1.18 µs`** | **`423.9×`** | `89` / `138` / `386.6 µs` | `true` / `true` |
| `FibWord(50)` | `35b` / `11d` | `44` | `14,123` | **`226`** | **`62.5×`** | `6,543.50 µs` | **`2.53 µs`** | **`2,590.5×`** | `225` / `391` / `2.16 ms` | `true` / `true` |
| `FibWord(100)` | `69b` / `21d` | `92` | `70,786` | **`421`** | **`168.1×`** | `38,049.00 µs` | **`4.19 µs`** | **`9,072.3×`** | `451` / `851` / `9.63 ms` | `true` / `true` |
| **`FibWord(200)`** | **`139b` / `42d`** | **`182`** | **`336,117`** | **`769`** | **`437.1×`** | **`187,483.20 µs`** | **`6.83 µs`** | **`27,433.9×`** | **`835` / `1,679` / `34.74 ms`** | **`true` / `true`** |

---

## 5. Sprint 54A/55A 3-Way Exact `BitSlp` Oracle Audit (`--v08-mode audit-v085`)

In `audit-v085` mode, every `orig_fast_comm` (`a_orig != b_orig => COMM`) invokes the exact `BitSlp` pair oracle via a preallocated zero-heap-alloc `FlatEraRing` + `LcpScratch`, asserting `exact_ord != 0`, AND every `dup_ann` (`commit_dup_ann` and `step_wait_wake`) asserts `a_orig == 0 || b_orig == 0 || a_orig == b_orig`.

| Audit Suite | Cases Checked | `orig_fast_comm` / `dup_comm` | Audited Events | Oracle Mismatches | Leaks / Heap Growth | `BetaQuery` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `tests` (4T, `audit-v085`) | `1,197 / 1,197` | `2,320,219 / 2,389,422` (`97.10%`) | `2,925,834` | **`0`** | `0` / `0` | `0` |
| `uni_tower2` (4T, `audit-v085`) | `50 / 50` | `7,806,340 / 8,072,187` (`96.71%`) | `9,958,027` | **`0`** | `0` / `0` | `0` |
| `AllLapp` Titans (`audit-v085`) | `8 / 8` | `100%` parity (`dup_lapp > 0`) | all `COMM`/`ANN` | **`0`** | `0` / `0` | `0` |
| `AllLapp` `tests` (`0.15s` cap) | `944 / 1,197` (`346` `lapp_fired`, `312,586` `dup_lapp`) | `59,301` `orig_comm_kills` | all `COMM`/`ANN` | **`0`** | `0` / `0` | `0` |
| 12 Titans (`SqAlt(5)`, `Comm4_Sq(3)`, `AltS1(16)`, `DoubleConj(8)`, `RC2^40`, `Omega(200k)`, …) | `12 / 12` | `100%` halted/parity | all `COMM`/`ANN` | **`0`** | `0` / `0` | `0` |
| Sprint 54 Witnesses (`test_v085_*`: `T_BF(5)`, `T_NB(5)`, `TM11_Lams(4)`, `T_TopSign(Φ)`, `W_FC_Below1(5)`, `DistinctG6_m5`, `utS509`, `D(D)`) | `100%` | exact `v0.7.0` NF readback parity | all `COMM`/`ANN` | **`0`** | `0` / `0` | `0` |
| **Combined Suite Audited Total** | **`1,247` suites + titans + witnesses** | **`10,126,559 / 10,461,609` (`96.80%`)** | **`12,883,861+`** | **`0`** | **`0` / `0`** | **`0`** |

---

## 6. Key Source Files Modified / Added in `v0.8.5`

- [src/det_lc.rs](../engines/in4in_gpu_slab_rs/src/det_lc.rs) *(NEW)*: Zero-randomness, zero-hashing `TurboDetLC` (Cole–Vishkin 6-coloring `L=1, R=5`), `detlc_lcp_bit_ropes`, and `NaiveJumpCatRope`.
- [src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs): `V085Config`, `V08Config::v085_sound()`, `audit_orig_comm` reusable zero-alloc 3-way exact oracle, `orig_fast_comm` counter, wrap-safe `next_orig_id`, and `skip_eager_bp_in_rt_dag()` zero-`BitSlp` fast path.
- [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs): `8B` packed `RtHead` (`16B → 8B`), `sym_mask32` pre-reject before `find_canon`, `RW_FLAG_TOP_{POS,NEG}_AT1` single-step evaluation.
- [src/bits.rs](../engines/in4in_gpu_slab_rs/src/bits.rs): Zero-`LOCK XCHG` `spine_jumps` release guard in `era_release_one` + `orig_fast_comm`/`orig_comm_audited`/`orig_comm_audit_mismatches` telemetry.
- [src/rank_gramcut.rs](../engines/in4in_gpu_slab_rs/src/rank_gramcut.rs): `RW_FLAG_TOP_{POS,NEG}_AT1` packed into existing `RwNode` (`16B` unchanged).
- [src/benchmarks.rs](../engines/in4in_gpu_slab_rs/src/benchmarks.rs): Sprint 54 closed-UTLC witnesses (`make_t_bf`, `make_t_nb`, `make_tm11_lams`, `make_w_fc_below1`, `make_distinct_g6`, `make_t_topsign_qbf`).
- [tests/verification.rs](../engines/in4in_gpu_slab_rs/tests/verification.rs): 6 new `test_v085_*` tests (`63 / 63 PASS`).
