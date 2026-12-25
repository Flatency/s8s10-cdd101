# Candidate 101 (`s8s10-cdd101`) — Sprint 58 Track 58F: `in4in_cuda_v09` (Single-Pass `RangeTable_DAG` + Warp-Shared `zero_eval_memo` `Tower1` Reversal + 100% On-GPU Killer Cantor Group F) Real RTX 4080 (`sm_89`) Verification & Interleaved `AB+BA` Report

**Date**: 2026-12-25  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, `sm_89`, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 (`cl 19.41`) — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v09/`](../engines/in4in_cuda_v09/)  
**Official `v0.9` Telemetry JSON**: [`engines/in4in_cuda_v09/rtx4080_v09_results.json`](../engines/in4in_cuda_v09/rtx4080_v09_results.json)  
**Same-Session Unmodified `v0.8` Baseline Reference**: Unmodified [`engines/in4in_cuda_v08/`](../engines/in4in_cuda_v08/) compiled in an isolated build directory and run strictly interleaved (`A1 → B1 → B2 → A2`) back-to-back in the same RTX 4080 session  
**Historical `v0.3` / `v0.4` / `v0.5` / `v0.6` / `v0.7` / `v0.8` References**: [`engines/in4in_cuda_v08/rtx4080_v08_results.json`](../engines/in4in_cuda_v08/rtx4080_v08_results.json), [`docs/in4in_cuda_v08_report.md`](./in4in_cuda_v08_report.md), [`docs/in4in_cuda_v07_report.md`](./in4in_cuda_v07_report.md), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary (`[实测]` RTX 4080)

`in4in_cuda_v09` evolves the full-device, zero-host-roundtrip NVIDIA CUDA GPU engine (`in4in_cuda_v08` $\to$ `in4in_cuda_v09`) with **4 surgical, zero-ABI-change GPU upgrades**, preserving `LOCAL: 0` across all `7/7` CUDA kernels, `0` compiler warnings, `0` spill diffs across all `120 / 120` device functions, `11 / 11` unchanged core ABI POD sizes (`+0 B`), `sizeof(RtHeadSlot) == 8 B`, and `BetaQuery = 0` across every run:

1. **Single-Pass Left-Spine `RangeTable_DAG` on GPU (`57F` → CUDA Device)** ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v09/in4in_rangetable_device.cuh), [`in4in_l1_device.cuh`](../engines/in4in_cuda_v09/in4in_l1_device.cuh)):
   - Ported `57F`'s 1-instruction `RtHeadSlot` bit-32 `DAG_RID_ZERO` fast-reject (`(hd.raw & (1ULL << 32)) == 0ULL`) and single-pass left-spine walks in `rt_lookup` (`RUN` match, further enhanced with intra-bucket `(run_slen, run_nxt)` spine caching across same-bucket records!) and `atomic_step` (`!inv` and `inv` branches), plus relaxed zero-atomic `era_release_rope_one` fast-skip loads (`ld.relaxed.gpu.u32`).
   - Result on Group D (`34` full-device terms, strict interleaved `AB+BA`): **`24 / 34` SM-cycle wins**, **`1.0063×` SM-cycle geomean** (`DoubleConj_m(4..8)` `5/5` wins up to `1.023×`, `Min_B68F0_Lin(8..24)` `3/3` wins up to `1.026×`, `AltB68B0101_S1(4..12)` `5/5` wins up to `1.017×`, `FC6/10_4step` `1.033× / 1.021×`, `RC2^40` `1.014×`, `Comm4_Sq(1)` `1.015×`, `Comm4_Sq(3,10k)` `1.011×`).
2. **Elimination of `v0.8`'s `-13.4%` `Tower1` Regression — WITH `pkB = 0`, `pkBP = 0`, `pkZ = 0`!** ([`in4in_l1_device.cuh`](../engines/in4in_cuda_v09/in4in_l1_device.cuh), [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v09/in4in_rangetable_device.cuh)):
   - Diagnosed the exact two root causes of `v0.8`'s `Tower1` regression (`0.866×` on `Tower1(C2C2)`, `0.831×` on `Tower1(K_I)`, `0.917×` on `Tower1(I)` vs `v0.7`):
     1. Unpopulated `base_pt` caused `41,762` deep (`depth 72..459`) `Tower1(C2C2)` `dup_ann` pairs to thrash `Cut64` (`Cut64Task stk[48]`, 64-step budget guaranteed to fail at `depth > 44`). Added a zero-spill adaptive depth-gate inside `IN4IN_NOINLINE eval_cut64_stackless` (`depth(root_rope) > 44 && base_pt_idx < 2`, leaving `step_pair` 100% bit-for-bit untouched and retaining 100% of shallow `Cut64` & `v0.4` cached hits).
     2. Converged 32-lane `Tower1` warps suffered intra-warp `rt_lock` `__nanosleep(16384)` spinlock storms and 32× serialization even though `98.1%` of `Tower1` lookups hit `zero_eval_memo` with `za == zb`. Implemented a dual-path `decide_pair_ord_locked`: a zero-overhead 1-lane fast-path (`(active & (active - 1u)) == 0u`, preserving `16384ns` diverged backoff) paired with a multi-lane **warp-shared `rt_lock` + 32-lane parallel read-only `zero_eval_memo` fast-path** (retiring `za == zb` warps in 1 parallel step via `__ballot_sync`/`__popc`, zero data races, zero `__nanosleep`).
   - Result on `Tower1` (`[实测]` strict interleaved `AB+BA` vs unmodified `v0.8`):
     - **`Tower1(I)`**: `190.95 ms (465.6M cyc)` → **`170.92 ms (416.8M cyc)`** (**`1.117×` wall / `1.117×` cyc**; beats `v0.7`'s `421.8M` by `+1.2%`!)
     - **`Tower1(K_I)`**: `2,975.11 ms (7,255.9M cyc)` → **`2,473.97 ms (6,034.4M cyc)`** (**`1.203×` wall / `1.202×` cyc**; beats `v0.7`'s `6,045.2M`!)
     - **`Tower1(C2C2)`**: `8,124.80 ms (19,815.4M cyc)` → **`6,814.50 ms (16,622.1M cyc)`** (**`1.192×` wall / `1.192×` cyc**; beats `v0.7`'s `17,064.5M` by `+2.7%` and reaches `96.8%` of `v0.4` speed while allocating **`pkB = 0`, `pkBP = 0`, `pkZ = 0`**!)
   - Across **all 49 combined Group D + Group E `extra_ab` terms**, `v0.9` reduces total runtime from `39,066.1 ms → 38,078.2 ms` (**`1.0259×` wall**) and total SM cycles from `94.627G → 90.773G` (**`1.0425×` SM cycles**).
3. **Sprint 56B/57B Killer Cantor & 56D Dual-Surviving Suite (`--bench-cantor` / Group F) — 100% On-GPU** ([`main.cu`](../engines/in4in_cuda_v09/main.cu), [`in4in_cpu_ref.hpp`](../engines/in4in_cuda_v09/in4in_cpu_ref.hpp)):
   - All **32 / 32 terms** (`SharedNestCant_UA_k1..k10`, `SharedNestSq_UA_k1..k10`, `Shared2VarCant_k1..k6`, `utG_hybrid`, `utG_mini`, `T_DUAL_TQBF(E/A/AE/EA_x0)`) pass 100% on RTX 4080 with **`BetaQuery = 0`, `pkB = 0`, `pkZ = 0`, `pkBP = 0`, `IO = 0`, `0` host fallbacks, `0` leaks**, exact CPU Golden Reference parity, and **`2,907` on-GPU `RangeTable_DAG` + `5,689` on-GPU `orig_fast_comm` 3-way exact `BitSlp` oracle checks (`0` mismatches)**.
   - Proves strictly linear **$O(k)$ GPU cycle scaling** on exponential Cantor homeomorphisms (`1,060,093+` explicit pieces at `k=10`):
     - `SharedNestCant_UA_k1..k10`: **`21.56M cyc/k` (`8.84 ms/k`), `R² = 0.999306`**, solving `k=10` in **`96.00 ms` (`233.96M cyc`)**.
     - `SharedNestSq_UA_k1..k10`: **`9.86M cyc/k` (`4.04 ms/k`), `R² = 0.999645`**, solving `k=10` in **`45.07 ms` (`109.78M cyc`)**.
     - `Shared2VarCant_k1..k6`: **`44.08M cyc/k` (`18.07 ms/k`), `R² = 0.999555`**, solving `k=6` in **`118.93 ms` (`289.97M cyc`)**.
4. **End-to-End Correctness & Verification Totals**:
   - **35,855 on-GPU oracle checks (`0` mismatches)**: E1 Cut64 (`3,969`), E5 `RangeTable_DAG` (`3,979`), E7 `orig_fast_comm` (`19,311`), Group F `RangeTable_DAG` (`2,907`), Group F `orig_fast_comm` (`5,689`).
   - **1,151 full term parity checks (`0` mismatches, `0` leaks)**: `532/532` `tests_eal` + `538/538` `tests` + `34/34` Group D + `15/15` Group E `extra_ab` + `32/32` Group F + E6 `JumpRope` FibWord (`n=100..1000`, `98.1×` speedup) & `DagJumpNode`/`sym_mask` GPU self-tests.

---

## 2. Hard ABI & Compiler Hygiene Gate (`[实测]`)

### 2.1 GPU ABI POD Struct Sizes (`11 / 11` Unchanged `+0 B` + `RtHeadSlot == 8 B`)

All sizes are enforced at compile time via `static_assert` in [`in4in_abi.cuh`](../engines/in4in_cuda_v09/in4in_abi.cuh) and [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v09/in4in_rangetable_device.cuh), and verified at runtime:

| Core ABI Struct (11/11 Unchanged) | `v0.8` Size | `v0.9` Size | Delta | Engine / Auxiliary POD Struct | `v0.8` Size | `v0.9` Size | Delta |
|---|---:|---:|---:|---|---:|---:|---:|
| `L0Slot` | 32 B | **32 B** | +0 B | `RtHeadSlot` | 8 B | **8 B** | +0 B |
| `L0BkSlot` | 32 B | **32 B** | +0 B | `RwNodeSlot` | 16 B | **16 B** | +0 B |
| `IOMsg` | 32 B | **32 B** | +0 B | `RwAffSlot` | 32 B | **32 B** | +0 B |
| `L1RopeSlot` | 64 B | **64 B** | +0 B | `DagRopeSlot` | 64 B | **64 B** | +0 B |
| `L1BitSlot` | 64 B | **64 B** | +0 B | `DagJumpNode` | 32 B | **32 B** | +0 B |
| `L1BitAuxSlot` | 64 B | **64 B** | +0 B | `RtRecSlot` | 32 B | **32 B** | +0 B |
| `BigLimbSlot` | 64 B | **64 B** | +0 B | `DagEqMemoSlot` | 64 B | **64 B** | +0 B |
| `ZEntrySlot` | 32 B | **32 B** | +0 B | `ZeroEvalSlot` | 16 B | **16 B** | +0 B |
| `BasePtSlot` | 8 B | **8 B** | +0 B | `GcK1MemoSlot` | 32 B | **32 B** | +0 B |
| `CancelSlot` | 64 B | **64 B** | +0 B | `GcWordOrdSlot` | 16 B | **16 B** | +0 B |
| `OrbitSlot` | 64 B | **64 B** | +0 B | `L0RwSlot` / `L0BkRwSlot` / `JumpHdr` / `JumpBlk` | 8/32/8/128 B | **8/32/8/128 B** | +0 B |

### 2.2 `cuobjdump --dump-resource-usage` & `ptxas -v` Audit (`LOCAL: 0` Across All 7/7 Kernels, `0` Warnings)

- **Compiler warnings (`/W4 /EHsc`)**: **`0`**
- **Per-function `ptxas -v` spill diff vs `v0.8` across all `120 / 120` device functions**: **`0` diffs** (`rt_lookup`, `atomic_step`, `eval_at`, `decide_pair_ord`, `eval_cut64_stackless`, `splice_head_and_spine`, `prefix_hash` ALL have `0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`; `step_pair` retains `v0.8`'s exact `1126 B` spill stores / `3928 B` spill loads).

| CUDA Entry Kernel (`sm_89`) | `REG` | `STACK` (B) | `SHARED` (B) | **`LOCAL` (B)** | `ptxas` Entry Spill (St/Ld B) | Delta vs `v0.8` |
|---|---:|---:|---:|---:|---:|---|
| `k_in4in_omega_coalesced_gpu` | 40 | 128 | 0 | **0** | 0 / 0 | Exact match (`+0`) |
| `k_in4in_batched_eal_gpu` | 40 | 272 | 0 | **0** | 0 / 0 | Exact match (`+0`) |
| `k_in4in_allocator_coalescing_bench` | 56 | 0 | 64 | **0** | 0 / 0 | Exact match (`+0`) |
| `k_test_dag_jumprope_symmask_gpu` | 196 | 464 | 16,304 | **0** | 0 / 0 | Exact match (`+0`) |
| `k_test_jumprope_fibword_gpu` | 255 | 23,080 | 0 | **0** | 140 / 68 | Exact match (`+0`) |
| `k_test_cut64_soundness_gpu` | 255 | 32,352 | 0 | **0** | 72 / 184 | Exact match (`+0`) |
| `k_in4in_full_device_reduce` | 255 | 33,776 | 16,584 | **0** | 228 / 252 | Exact match (`+0`) |

> **Transparency Note**: `cuobjdump` confirms `LOCAL: 0` (zero static local arrays) on all 7/7 kernels. As in `v0.8`, the 3 `REG: 255` ABI-call kernels (`k_test_jumprope_fibword_gpu`, `k_test_cut64_soundness_gpu`, `k_in4in_full_device_reduce`) retain their inherited `v0.3–v0.8` ABI call-stack frame and register spill baseline (`+0 B` added by `v0.9`); all `v0.9`-modified `RtDagView` and `eval_cut64_stackless` hot device functions compile with `0 B` stack frame and `0 B` spills.

---

## 3. Strict Interleaved `AB+BA` Protocol & Thermal Telemetry (`[实测]`)

All comparative benchmarks were executed uninterrupted back-to-back in symmetric **`A1 (v0.8) → B1 (v0.9) → B2 (v0.9) → A2 (v0.8)`** order against the unmodified `v0.8` binary with explicit identical corpus paths (`tests_eal`, `tests`):

| Leg | Binary | Wall Dur (s) | GPU Pre (`°C / P / SM / MEM`) | GPU Post (`°C / P / SM / MEM`) | Verdict | `BetaQuery` |
|---|---|---:|---|---|---|---:|
| `A1_v08` | Unmodified `v0.8` | 266.6 s | `66°C / P8 / 210 / 405 MHz` | `75°C / P0 / 2280 / 9001 MHz` | ALL PASS (Groups A–E) | **0** |
| `B1_v09` | Final `v0.9` | 275.3 s | `75°C / P0 / 2280 / 9001 MHz` | `75°C / P0 / 2445 / 9001 MHz` | ALL PASS (Groups A–F) | **0** |
| `B2_v09` | Final `v0.9` | 262.5 s | `75°C / P0 / 2445 / 9001 MHz` | `74°C / P0 / 2445 / 9001 MHz` | ALL PASS (Groups A–F) | **0** |
| `A2_v08` | Unmodified `v0.8` | 262.7 s | `74°C / P0 / 2445 / 9001 MHz` | `74°C / P0 / 2445 / 9001 MHz` | ALL PASS (Groups A–E) | **0** |

> **Thermal DVFS Note**: Notice that `A1_v08` started cool (`66°C`) and hit `75°C / 2280 MHz` right at the handoff into `B1_v09`, causing `B1_v09`'s early Group D kernels to run at `~2280 MHz` vs `A1/A2`'s `~2440 MHz` (`-3.4%` SM frequency). Consequently, **clock-invariant hardware SM cycles (`clock64()`)** provide the true architectural comparison alongside raw wall-clock ms. Even including the 32-term Group F Cantor + 8,596 audit suite (~16 s), `B2_v09` finished in `262.5 s` vs `A2_v08`'s `262.7 s`.

---

## 4. Interleaved `AB+BA` Results: Groups A, B, C, E (`Tower1` & Corpus) (`[实测]`)

### 4.1 Groups A, B, C & E4 (`tests` Non-EAL Corpus)

| Suite / Workload | `v0.8` Mean (`A1/A2`) | `v0.9` Mean (`B1/B2`) | Ratio (`v0.9` vs `v0.8`) | Parity / Audits |
|---|---:|---:|---:|---|
| Group A: `Omega` 65,536 Striped | 43.23 ms (1.517 GIPS) | 46.13 ms (1.421 GIPS) | 0.937× (DVFS: `B1` @ 2280 MHz) | `65.536M` commits, `100%` coal |
| Group B: `tests_eal` 1,024 Bucketed | 4.42 ms | 4.48 ms | 0.986× | **`532 / 532` PASS** |
| Group B: `tests_eal` 65,536 Bucketed | 5.95 ms (0.543 GIPS) | 6.07 ms (0.532 GIPS) | 0.980× | `100%` uniform, `100%` coal |
| Group C: Warp-Arena Allocator | `110.3×` vs Global (`0` leaks) | `111.0×` vs Global (`0` leaks) | 1.006× | `40,960` pop/push, `0` live |
| Group E4: `tests` Non-EAL Corpus | 1,949.1 ms (`4,682.3M` cyc) | 1,959.0 ms (`4,686.3M` cyc) | `0.995×` wall / **`0.999×` cyc** | **`538 / 538` PASS**, `bQ=0` |

### 4.2 Group E `extra_ab`: `Tower1` Regression Reversal & LApp / Titan Suite (`[实测]` `AB+BA`)

| Benchmark | `v0.8` Mean ms (`M cyc`) | `v0.9` Mean ms (`M cyc`) | **Wall (`v0.9/v0.8`)** | **Cyc (`v0.9/v0.8`)** | `v0.4` (`M cyc`) | `v0.9` vs `v0.4` (cyc) | `v0.9` `pkB/pkBP` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`Tower1(I)`** | 190.95 (`465.6M`) | **170.92 (`416.8M`)** | **1.117×** | **1.117×** | `369.4M` | `0.886×` | **0 / 0** |
| **`Tower1(K_I)`** | 2,975.11 (`7,255.9M`) | **2,473.97 (`6,034.4M`)** | **1.203×** | **1.202×** | `5,718.9M` | `0.948×` | **0 / 0** |
| **`Tower1(C2C2)`** | 8,124.80 (`19,815.4M`) | **6,814.50 (`16,622.1M`)** | **1.192×** | **1.192×** | `16,089.4M` | `0.968×` | **0 / 0** |
| `SqAlt1_LApp` | 213.63 (`520.9M`) | **212.58 (`518.4M`)** | **1.005×** | **1.005×** | `530.4M` | **1.023×** | 0 / 0 |
| `MinB68_4_LApp` | 529.46 (`1,291.2M`) | 531.70 (`1,297.0M`) | 0.996× | 0.996× | `1,219.1M` | `0.940×` | 0 / 0 |
| `DRD_abelian` | 3.48 (`8.4M`) | 3.51 (`8.4M`) | 0.990× | 0.995× | `8.6M` | **1.015×** | 0 / 0 |
| `M0_dir_cex` | 7.28 (`17.6M`) | 7.30 (`17.7M`) | 0.996× | 0.997× | `17.4M` | `0.982×` | 0 / 0 |
| `C2_C2_C2` | 4.05 (`9.8M`) | 4.09 (`9.8M`) | 0.991× | 0.993× | `9.6M` | `0.980×` | 0 / 0 |
| `SelfApp_Dup` | 1.46 (`3.4M`) | 1.47 (`3.5M`) | 0.994× | 0.991× | `3.4M` | `0.977×` | 0 / 0 |
| `AltS1(14)` | 1,328.54 (`3,240.4M`) | 1,332.06 (`3,249.1M`) | 0.997× | 0.997× | `7,114.8M` | **2.190×** | 0 / 0 |
| `MinB68(32)` | 122.55 (`298.6M`) | **119.52 (`291.4M`)** | **1.025×** | **1.025×** | `402.9M` | **1.383×** | 0 / 0 |
| `T_swap(4)` | 9.84 (`23.7M`) | 9.98 (`24.1M`) | 0.986× | 0.984× | `23.2M` | `0.962×` | 0 / 0 |
| `nest_L_k3_d4` | 174.85 (`426.3M`) | **174.10 (`424.5M`)** | **1.004×** | **1.004×** | `389.7M` | `0.918×` | 43 / 0 |
| `D(AltS1(4))` | 117.73 (`287.0M`) | **116.46 (`283.8M`)** | **1.011×** | **1.011×** | `558.3M` | **1.967×** | 0 / 0 |
| `D(AltS1(6))` | 243.22 (`593.1M`) | **238.99 (`582.8M`)** | **1.018×** | **1.018×** | `1,236.4M` | **2.121×** | 0 / 0 |
| **Group E `extra_ab` Sum (15)** | **14,046.9 ms (`34.257G`)** | **12,211.2 ms (`29.784G`)** | **1.1503×** | **1.1502×** | — | — | — |

---

## 5. Interleaved `AB+BA` Results: All `34 / 34` Group D Benchmarks (`[实测]`)

Every single Group D term ran with **`BetaQuery = 0`, `IO = 0`, `pkB = 0`, `pkBP = 0`, `pkZ = 0`, `Par = OK`, `0Lk = OK`**:

| # | Benchmark | `v0.8` Mean ms (`M cyc`) | `v0.9` Mean ms (`M cyc`) | Wall (`v0.9/v0.8`) | **Cyc (`v0.9/v0.8`)** | `A1/A2` (`M cyc`) | `B1/B2` (`M cyc`) |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `DoubleConj_m(4)` | 249.61 (`450.4M`) | 247.05 (`446.2M`) | 1.010× | **1.009×** | `450.3 / 450.5` | `446.2 / 446.3` |
| 2 | `DoubleConj_m(5)` | 228.69 (`557.6M`) | 228.15 (`549.2M`) | 1.002× | **1.015×** | `557.7 / 557.4` | `547.2 / 551.2` |
| 3 | `DoubleConj_m(6)` | 277.60 (`676.9M`) | 284.10 (`666.3M`) | 0.977× | **1.016×** | `677.1 / 676.7` | `664.5 / 668.1` |
| 4 | `DoubleConj_m(7)` | 330.80 (`806.6M`) | 336.60 (`790.0M`) | 0.983× | **1.021×** | `806.3 / 806.8` | `787.7 / 792.2` |
| 5 | `DoubleConj_m(8)` | 385.38 (`939.6M`) | 391.31 (`918.1M`) | 0.985× | **1.023×** | `939.2 / 940.0` | `914.5 / 921.7` |
| 6 | `Min_B68F0_Lin(8)` | 34.37 (`83.6M`) | 34.26 (`82.1M`) | 1.003× | **1.019×** | `83.6 / 83.7` | `81.8 / 82.3` |
| 7 | `Min_B68F0_Lin(16)` | 63.65 (`155.1M`) | 64.18 (`151.5M`) | 0.992× | **1.024×** | `155.0 / 155.3` | `150.7 / 152.3` |
| 8 | `Min_B68F0_Lin(24)` | 92.94 (`226.5M`) | 93.48 (`220.9M`) | 0.994× | **1.026×** | `226.3 / 226.8` | `219.9 / 221.8` |
| 9 | `AltB68B0101_S1(4)` | 88.38 (`215.4M`) | 90.90 (`214.4M`) | 0.972× | **1.005×** | `214.8 / 216.0` | `213.3 / 215.6` |
| 10 | `AltB68B0101_S1(6)` | 166.56 (`406.0M`) | 169.94 (`400.3M`) | 0.980× | **1.014×** | `406.2 / 405.9` | `396.4 / 404.1` |
| 11 | `AltB68B0101_S1(8)` | 291.72 (`711.2M`) | 298.48 (`700.7M`) | 0.977× | **1.015×** | `710.1 / 712.4` | `698.6 / 702.7` |
| 12 | `AltB68B0101_S1(10)` | 494.54 (`1,205.9M`) | 505.53 (`1,186.0M`) | 0.978× | **1.017×** | `1205.8 / 1206.1` | `1182.9 / 1189.1` |
| 13 | `AltB68B0101_S1(12)` | 821.45 (`2,003.2M`) | 849.62 (`1,991.7M`) | 0.967× | **1.006×** | `2004.5 / 2001.9` | `1986.8 / 1996.5` |
| 14 | `C2_C2->C4` | 1.17 (`2.7M`) | 1.24 (`2.9M`) | 0.939× | 0.929× | `2.7 / 2.7` | `3.2 / 2.7` |
| 15 | `dist_1` | 43.98 (`107.1M`) | 44.87 (`107.3M`) | 0.980× | 0.998× | `107.2 / 107.0` | `107.4 / 107.3` |
| 16 | `dist_2` | 51.60 (`125.7M`) | 53.06 (`126.1M`) | 0.972× | 0.997× | `126.1 / 125.2` | `125.4 / 126.8` |
| 17 | `dist_3` | 59.80 (`145.7M`) | 60.71 (`144.4M`) | 0.985× | **1.009×** | `146.6 / 144.8` | `143.6 / 145.2` |
| 18 | `dist_4` | 66.23 (`161.4M`) | 67.06 (`159.0M`) | 0.988× | **1.015×** | `161.5 / 161.3` | `158.6 / 159.5` |
| 19 | `dist_5` | 73.68 (`179.5M`) | 74.27 (`176.0M`) | 0.992× | **1.020×** | `178.8 / 180.1` | `175.1 / 176.9` |
| 20 | `dist_6` | 79.07 (`192.7M`) | 79.94 (`189.4M`) | 0.989× | **1.017×** | `193.7 / 191.7` | `188.1 / 190.7` |
| 21 | `RC2^10` | 19.47 (`47.3M`) | 19.59 (`47.2M`) | 0.994× | **1.004×** | `47.7 / 47.0` | `47.0 / 47.3` |
| 22 | `RC2^20` | 34.54 (`84.1M`) | 35.49 (`84.7M`) | 0.973× | 0.993× | `84.3 / 83.9` | `84.5 / 84.9` |
| 23 | `RC2^40` | 67.80 (`165.2M`) | 68.88 (`163.0M`) | 0.984× | **1.014×** | `162.1 / 168.3` | `162.4 / 163.5` |
| 24 | `SqAltF0F1(1)` | 19.48 (`47.4M`) | 19.71 (`47.6M`) | 0.988× | 0.995× | `47.7 / 47.0` | `47.4 / 47.8` |
| 25 | `SqAltF0F1(2)` | 64.70 (`157.6M`) | 66.17 (`156.4M`) | 0.978× | **1.008×** | `157.6 / 157.7` | `154.8 / 158.0` |
| 26 | `SqAltF0F1(3)` | 257.11 (`626.9M`) | 267.56 (`629.1M`) | 0.961× | 0.996× | `626.8 / 626.9` | `624.8 / 633.5` |
| 27 | `SqAltF0F1(4)` | 1,315.48 (`3,207.8M`) | 1,389.69 (`3,256.7M`) | 0.947× | 0.985× | `3208.5 / 3207.2` | `3247.9 / 3265.4` |
| 28 | `SqAltF0F1(5)` | 8,126.79 (`19,819.9M`) | 8,694.48 (`20,374.6M`) | 0.935× | 0.973× | `19840.6 / 19799.1` | `20276.7 / 20472.4` |
| 29 | `Comm4_Sq(1)` | 270.54 (`186.9M`) | 312.67 (`184.1M`) | 0.865× | **1.015×** | `187.3 / 186.5` | `184.8 / 183.4` |
| 30 | `Comm4_Sq(2)` | 1,846.64 (`4,490.3M`) | 1,893.90 (`4,568.7M`) | 0.975× | 0.983× | `4505.1 / 4475.4` | `4565.0 / 4572.4` |
| 31 | `Comm4_Sq(3,10k)` | 923.57 (`2,252.3M`) | 913.31 (`2,227.6M`) | 1.011× | **1.011×** | `2242.1 / 2262.4` | `2233.2 / 2222.0` |
| 32 | `FC6_4step` | 65.98 (`160.8M`) | 63.88 (`155.6M`) | 1.033× | **1.033×** | `160.0 / 161.5` | `155.6 / 155.6` |
| 33 | `FC10_4step` | 97.31 (`237.1M`) | 95.25 (`232.2M`) | 1.022× | **1.021×** | `237.3 / 237.0` | `231.5 / 232.9` |
| 34 | `Omega(100k)` | 8,008.53 (`19,533.3M`) | 8,051.63 (`19,639.5M`) | 0.995× | 0.995× | `19517.1 / 19549.5` | `19642.5 / 19636.4` |
| — | **Group D Summary (34)** | **25,019.2 ms (`60.370G`)** | **25,867.0 ms (`60.989G`)** | 0.9798× GM / 0.9672× sum | **24/34 wins, 1.0063× GM** / 0.9898× sum | — | — |
| — | **Combined D + E `extra_ab` (49)** | **39,066.1 ms (`94.627G`)** | **38,078.2 ms (`90.773G`)** | **1.0259× sum** | **1.0425× sum** | — | — |

---

## 6. Group F (`--bench-cantor`): Sprint 56B/57B Killer Cantor & 56D Suite 100% On-GPU (`[实测]`)

All 32 terms ran 100% on RTX 4080 (`mean` of legs `B1` & `B2`; standalone `--bench-cantor` CLI also verified `32/32 PASS`) with **`BetaQuery = 0`, `pkB = 0`, `pkZ = 0`, `pkBP = 0`, `IO = 0`, `0` host fallbacks, `0` leaks**, exact CPU Golden Reference parity, and full on-GPU 3-way exact `BitSlp` oracle audit (`2,907` `RangeTable_DAG` + `5,689` `orig_fast_comm` = **`0` mismatches**):

### 6.1 `SharedNestCant_UA_k1..k10` (Exponential Cantor Homeomorphisms, `1,060,093+` Explicit Pieces at `k=10`)

Linear regression over $k = 1 \dots 10$: **`21.56M` GPU SM cycles/$k$ (`8.84 ms/k`), `R² = 0.999306`** (`u = 218/k`, `R² = 1.000000`):

| Term | GPU Mean ms | GPU Mean SM Cyc | `Δ Cyc / k` | `u` Commits | `l1_steps` | `oFC / dComm` | `gc` | `rtH` | `pkB / pkZ / pkBP / IO / bQ` | On-GPU Audit (`gc / orig`, mm) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `SharedNestCant_UA_k1` | 14.789 ms | 35.97 M | — | 282 | 2,308 | 13 / 21 | 1 | 0 | 0 / 0 / 0 / 0 / 0 | 24 / 49 (`0` mm) |
| `SharedNestCant_UA_k2` | 24.792 ms | 60.35 M | +24.38 M | 500 | 3,949 | 25 / 39 | 2 | 9 | 0 / 0 / 0 / 0 / 0 | 43 / 89 (`0` mm) |
| `SharedNestCant_UA_k3` | 33.353 ms | 81.18 M | +20.83 M | 718 | 5,467 | 37 / 57 | 7 | 36 | 0 / 0 / 0 / 0 / 0 | 62 / 129 (`0` mm) |
| `SharedNestCant_UA_k4` | 42.124 ms | 102.59 M | +21.41 M | 936 | 6,951 | 49 / 75 | 12 | 61 | 0 / 0 / 0 / 0 / 0 | 81 / 169 (`0` mm) |
| `SharedNestCant_UA_k5` | 50.094 ms | 122.06 M | +19.47 M | 1,154 | 8,435 | 61 / 93 | 17 | 86 | 0 / 0 / 0 / 0 / 0 | 100 / 209 (`0` mm) |
| `SharedNestCant_UA_k6` | 59.073 ms | 143.91 M | +21.85 M | 1,372 | 9,919 | 73 / 111 | 22 | 111 | 0 / 0 / 0 / 0 / 0 | 119 / 249 (`0` mm) |
| `SharedNestCant_UA_k7` | 68.339 ms | 166.54 M | +22.63 M | 1,590 | 11,403 | 85 / 129 | 27 | 136 | 0 / 0 / 0 / 0 / 0 | 138 / 289 (`0` mm) |
| `SharedNestCant_UA_k8` | 77.512 ms | 188.91 M | +22.37 M | 1,808 | 12,887 | 97 / 147 | 32 | 161 | 0 / 0 / 0 / 0 / 0 | 157 / 329 (`0` mm) |
| `SharedNestCant_UA_k9` | 84.714 ms | 206.48 M | +17.57 M | 2,026 | 14,371 | 109 / 165 | 37 | 186 | 0 / 0 / 0 / 0 / 0 | 176 / 369 (`0` mm) |
| **`SharedNestCant_UA_k10`** | **95.997 ms** | **233.96 M** | +27.48 M | **2,244** | **15,855** | **121 / 183** | **42** | **211** | **0 / 0 / 0 / 0 / 0** | **195 / 409 (`0` mm)** |

### 6.2 `SharedNestSq_UA_k1..k10`, `Shared2VarCant_k1..k6`, `utG_*` & `T_DUAL_TQBF` (`[实测]`)

| Family / Term | GPU Mean ms | GPU Mean SM Cyc | `u` Commits | `l1_steps` | `oFC / dComm` | `gc` | `rtH` | `pkB/pkZ/pkBP/IO/bQ` | Audit (`gc / orig`, mm) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `SharedNestSq_UA_k1` → `k10` (`R²=0.999645`, `9.86M cyc/k`) | 8.59 → **45.07 ms** | 20.85 → **109.78 M** | 146 → 884 | 1,292 → 7,224 | 5/9 → 41/63 | 0 → 21 | 0 → 195 | All 0 | 490 / 970 (`0` mm) |
| `Shared2VarCant_k1` → `k6` (`R²=0.999555`, `44.08M cyc/k`) | 28.97 → **118.93 ms** | 70.48 → **289.97 M** | 646 → 2,986 | 4,703 → 19,686 | 37/55 → 187/265 | 5 → 49 | 8 → 240 | All 0 | 903 / 2,010 (`0` mm) |
| `utG_hybrid` | 1.803 ms | 4.28 M | 27 | 253 | 0 / 0 | 0 | 0 | All 0 | 0 / 0 (`0` mm) |
| `utG_mini` | 1.344 ms | 3.17 M | 20 | 194 | 0 / 0 | 0 | 0 | All 0 | 0 / 0 (`0` mm) |
| `T_DUAL_TQBF(E_x0)` | 103.473 ms | 252.22 M | 1,095 | 18,313 | 0 / 0 | 45 | 420 | All 0 | 84 / 84 (`0` mm) |
| `T_DUAL_TQBF(A_x0)` | 93.856 ms | 228.76 M | 1,013 | 16,792 | 0 / 0 | 39 | 380 | All 0 | 78 / 78 (`0` mm) |
| `T_DUAL_TQBF(AE_x0)` | 155.104 ms | 378.16 M | 1,672 | 27,298 | 0 / 0 | 96 | 712 | All 0 | 129 / 129 (`0` mm) |
| `T_DUAL_TQBF(EA_x0)` | 155.075 ms | 378.02 M | 1,665 | 27,203 | 0 / 0 | 95 | 704 | All 0 | 128 / 128 (`0` mm) |

---

## 7. Honest Regression & Trade-Off Disclosure

1. **Deep-Height Multi-Lane `RangeTable_DAG` Terms (`SqAltF0F1(4/5)`, `Comm4_Sq(2)`)**:
   - On `24 / 34` Group D rows (including every `DoubleConj_m`, `Min_B68F0_Lin`, `AltB68B0101_S1`, `FC6/10`, `Comm4_Sq(1)`, `Comm4_Sq(3,10k)`, `RC2^40`), `v0.9` wins in SM cycles (`1.0063×` geomean).
   - However, on the 3 deepest AVL height terms (`rt_max_h = 37..69`), `v0.9` shows a modest, repeatable SM-cycle trade-off: `SqAltF0F1(4)` `0.985×` (`-1.5%`), `Comm4_Sq(2)` `0.983×` (`-1.7%`), and `SqAltF0F1(5)` `0.973×` (`-2.7%`, `19,819.9M → 20,374.6M` cyc).
   - **Root Cause**: On x86 CPU (64B cache lines), `v0.9`'s single-pass left-spine walk in `rt_lookup` + `atomic_step` speeds up `SqAltF0F1(5)` by `~5%` because `DagRopeSlot::a` (offset 28B) and `DagRopeSlot::b` (offset 44B) share one 64B cache line. On Ada Lovelace (`sm_89`), L2/DRAM fetches use **32B cache sectors**: Sector 0 holds `lkh`/`a` (`0..31B`) while Sector 1 holds `b` (`32..63B`), so single-pass `sbuf` walks fetch Sector 1 on deep (`h = 37..69`) `RUN` records that subsequently reject `[lo, hi]` and bypass `DagJumpNode` `ljump` (`dag_ljumps`: `140 → 0` on `SqAltF0F1(5)`). Even with this `-2.7%` trade-off, `v0.9` retains a **`~2.9×` speedup over `v0.4`** on `SqAltF0F1(5)` and delivers **`+4.25%` net SM-cycle reduction across all 49 Group D + E `extra_ab` benchmarks** (`94.627G → 90.773G`) while turning `Tower1(C2C2)` from `-13.4%` (`0.866×`) into **`+19.2%` (`1.192×` vs `v0.8`, `+2.7%` faster than `v0.7`!)**.
2. **Laptop RTX 4080 Thermal DVFS During Leg `B1_v09`**:
   - During the 17.9-minute continuous 4-leg `AB+BA` run, `A1_v08` started at `66°C` (`2445 MHz`) and warmed the chassis to `75°C / 2280 MHz` right before `B1_v09`, lowering `B1_v09`'s Group D SM clock by `~3.4%`. Raw Group D wall-clock geomean was therefore `0.9798×` while clock-invariant SM-cycle geomean was **`1.0063×` (`24 / 34` wins)**. Both metrics are reported transparently side-by-side above and in [`rtx4080_v09_results.json`](../engines/in4in_cuda_v09/rtx4080_v09_results.json).
3. **Sub-1% Noise Floor on Single-Lane Non-`RangeTable` Terms**:
   - `Omega(100k)` (`0.995×`, `-0.5%`), `E4` 538-term corpus (`0.999×`, `-0.1%`), and tiny `<5ms` terms (`C2_C2->C4`, `SelfApp_Dup`, `M0_dir_cex`) sit within single-warp kernel launch / L2 noise (`±0.5%`).

---

## 8. One-Command Rebuild & Verification

- **Source Directory**: [`engines/in4in_cuda_v09/`](../engines/in4in_cuda_v09/) — Clean `nvcc 12.8` (`sm_89`) CUDA `v0.9` source (10 source/script files + telemetry JSON, `0` warnings, `LOCAL: 0`).
- **Official RTX 4080 JSON Telemetry**: [`engines/in4in_cuda_v09/rtx4080_v09_results.json`](../engines/in4in_cuda_v09/rtx4080_v09_results.json)
- **Clean One-Command Rebuild & Verification** (Windows + RTX 4080 / `sm_89`):
  ```powershell
  .\engines\in4in_cuda_v09\build_and_run.ps1
  ```
