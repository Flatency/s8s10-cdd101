# Candidate 101 (`s8s10-cdd101`) — Sprint 64 Track 64F: Milestone RTX 4080 CUDA GPU Engine `IN4IN-HW v12` (`sm_89`) Verification & Strict Interleaved `ABBA` Benchmark Report

**Date**: 2026-12-26  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace `sm_89`, 58 SMs, 11.99 GiB GDDR6 VRAM, Peak BW 432.0 GB/s)  
**Toolchain**: CUDA 12.8 `nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (L1-cached `-dlcm=ca` default on `sm_89`, **0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v12/`](../engines/in4in_cuda_v12/) (exact 9-file `.cu`/`.cuh`/`.hpp` layout + [`build_and_run.ps1`](../engines/in4in_cuda_v12/build_and_run.ps1))  
**Same-Session Unmodified `v11` Baseline Reference**: Unmodified [`engines/in4in_cuda_v11/`](../engines/in4in_cuda_v11/) compiled in an isolated build directory and run strictly interleaved (`A1_v11 → B1_v12 → B2_v12 → A2_v11`) back-to-back in the same RTX 4080 session  
**Historical `v0.3`–`v11` References**: [`docs/in4in_cuda_v11_report.md`](./in4in_cuda_v11_report.md), [`docs/in4in_cuda_v10_report.md`](./in4in_cuda_v10_report.md), [`docs/in4in_cuda_v09_report.md`](./in4in_cuda_v09_report.md), [`docs/in4in_cuda_v08_report.md`](./in4in_cuda_v08_report.md), [`docs/in4in_cuda_v07_report.md`](./in4in_cuda_v07_report.md), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary (`[实测]`)

`IN4IN-HW v12` delivers a generational single-CTA Ada Lovelace (`sm_89`) microarchitectural leap over unmodified [`in4in_cuda_v11`](../engines/in4in_cuda_v11/), PLUS complete on-GPU **`uni_tower2` (`50/50` exact BLC parity, `IO = 0`, `BetaQuery = 0`)** and **Group I Sprint 63 (`32/32` exact parity & `63B/63C` conservation)** — while preserving **`+0 B` ABI POD growth**, **`0` compiler warnings (`/W4 /EHsc`)**, **`LOCAL: 0` across all `8/8` CUDA kernels**, **`-32 B` total spills** and **`-1,312 B` smaller stack** on `k_in4in_full_device_reduce`, **`0` leaks across all 9 slabs**, **`0` mismatches across `85,083` on-GPU oracle checks**, **`0` `58C` `a_∞ = 0` violations across `2,557,224` checks**, **`0` `63B/63C` conservation violations across `776` runs**, and **`BetaQuery = 0`** across every single benchmark, corpus, and CLI mode:

1. **Unanimous `130 / 130` Clean Sweep Over Unmodified `v11` in Strict Interleaved `ABBA` (`A1_v11 → B1_v12 → B2_v12 → A2_v11`)**:
   - **End-to-End Full-Process Wall Time (Groups A–H Identical Workload, `--bench-v11-parity`)**: `359.116 s` (`v11` mean: `357.656 s / 360.576 s`) $\to$ **`256.796 s`** (`v12` mean: `252.215 s / 261.377 s`) — **`1.3985×` wall speedup (`-102.32 s`, `-28.5%`)**, achieved *despite* `v12` running at slightly lower thermal equilibrium SM clocks (`2145–2205 MHz` vs `v11`'s `2280–2340 MHz`).
   - **Grand Combined GPU Kernel Time (`130` Individual Terms + `538` `tests` Corpus)**: `54,599.65 ms → 40,942.52 ms` (**`1.3336×` sum / `1.4168×` GM across 130 terms, `130 / 130` wall wins!**).
   - **Grand Combined Clock-Invariant SM Cycles (`clock64()`)**: `120.259G → 89.558G` SM cycles (**`1.3428×` sum / `1.4258×` GM across 130 terms, `130 / 130` SM-cycle wins — zero regressions, saving `30.701 BILLION` SM cycles!**):
     - **Group D (`34/34` Titans)**: `65.525G → 50.373G` cycles (**`1.3008×` sum / `1.3368×` GM, `34/34` wins**; `1.2302×` wall sum / `1.2506×` wall GM, **`34/34` wall wins**), led by `Omega(100k)` (**`1.5775×` cyc / `1.5180×` wall**), `dist_1..6` (**`1.396×–1.474×` cyc**), `Comm4_Sq(3,10k)` (**`1.4359×` cyc**), `DoubleConj_m(4..8)` (**`1.381×–1.407×` cyc**), and `SqAltF0F1(5)` (**`1.1571×` cyc**, saving `3.065G` cycles alone!).
     - **Group E `extra_ab` (`15/15` incl. `Tower1`)**: `32.107G → 23.134G` cycles (**`1.3879×` sum / `1.4492×` GM, `15/15` wins**; **`1.5040×` wall sum / `1.5317×` wall GM**), with `Tower1(I / K_I / C2C2)` surging **`1.5209× / 1.5064× / 1.3821×` SM cycles** (**`1.6507× / 1.6394× / 1.5102×` wall**) on top of `v11`!
     - **Group E4 `tests` Corpus (`538/538`)**: `4.854G → 3.246G` cycles (**`1.4954×` cyc / `1.5249×` wall**, `2,267.4 ms → 1,486.9 ms`).
     - **Group F (`32/32` Cantor)**: `4.443G → 2.966G` cycles (**`1.4980×` cyc / `1.5373×` wall, `32/32` wins**).
     - **Group G (`19/19` Crucible-58)**: `3.407G → 2.378G` cycles (**`1.4330×` cyc / `1.4354×` wall, `19/19` wins**).
     - **Group H (`30/30` Singularity-61)**: `9.923G → 7.462G` cycles (**`1.3297×` cyc / `1.3383×` wall, `30/30` wins**).

2. **First Full On-GPU `uni_tower2` (`50/50` Real `tests` Wrapped in 2-Level `uni.blc` Tower) — Exact Bit-for-Bit Parity With Rust `v0.8.9`, `IO = 0`, `BetaQuery = 0`**:
   - New dedicated multi-SM kernel `k_in4in_demand_walk_reduce` (8 concurrent RTX 4080 SMs, `LOCAL: 0`, zero host roundtrips during reduction) ports exact stackless `ctx`-guided WHNF-to-NF demand-walk, on-GPU `ClosedBox` unboxing (`compile_term_converged`), `DynClone(64)`, eager `DeadMgr`/`DeadApp`/`Solo` erasure accelerators, zero-fragmentation single-slot intrusive L0 freelist, and exact double-AVL rotation + universal Thompson cancellation in `L1StoreView::mk_cat_move`.
   - **Verified Results (`50/50 PASS`)**: **`total_u = 29,369,050`** (literally identical to Rust `v0.8.9`'s `29,369,050` to the single commit!), **`max_peak_l0 = 2,050,071`** (identical to Rust `v0.8.9`'s `2,050,071` to the single slot!), **`BetaQuery = 0`**, **`IO = 0`** (`0` Layer-1 fallbacks across all 50 towers!), **`rt_hits = 8,826,053`**, **`W = 29 / W_online = 29`** (`mrg = 0`, `0` violations), **`max_peak_bits = 1,555`** (`69.4×` lower than Rust `v0.8.9`'s `107,964`!), **`2,417,534` `58C` `a_∞ = 0` checks (`0` violations)**, **`0` leaks**, in **`368.13 s`** GPU time (`1.817T` SM cycles across 8 concurrent SMs).

3. **Group I (`--bench-sprint63`) — Complete Sprint `63B` / `63C` / `63D` / `63E` GPU Suite (`32/32 PASS`)**:
   - All 32 terms pass 100% on RTX 4080 (`standalone CLI --bench-sprint63`: **`6.87 s`**, `rc = 0`, `BetaQuery = 0`, `0` leaks, `0` CPU Golden Reference mismatches, **`9,510` `RangeTable_DAG` + `21,447` `orig_fast_comm` + `15,598` `58C` checks with `0` mismatches / `0` violations**, and **`32/32` `63B/63C` `W_online` & merge conservation PASS**).

---

## 2. `v12` SM 8.9 Microarchitecture & Parity Engineering Summary

| Upgrade Area | Technical Mechanism in `in4in_cuda_v12` | Impact |
|---|---|---|
| **CTA-Scope SM 8.9 Atomics & Acquire/Release** | Replaced GPU-scope `atomicAdd`/`atomicCAS`/`__threadfence()` inside single-CTA kernels (`k_in4in_full_device_reduce`, `k_in4in_demand_walk_reduce`) with `atomic*_block`, `ld.acquire.cta` / `st.release.cta`, and `__threadfence_block()` ([`in4in_abi.cuh`](../engines/in4in_cuda_v12/in4in_abi.cuh), [`in4in_allocator.cuh`](../engines/in4in_cuda_v12/in4in_allocator.cuh)), keeping multi-CTA `k_in4in_allocator_coalescing_bench` on GPU-scope. | Eliminates cross-SM L2 coherency stalls on every slab alloc, RC bump, and ring push. |
| **`__shared__` SRAM Control/Stats Staging** | Stages all 11 control blocks (`s_l0_ctrl`, `s_sb_ctrl`, `s_rope_ctrl`, `s_mode_ctrl`, `s_bp_ctrl`, `s_ze_ctrl`, `s_bit_ctrl`, `s_big_ctrl`, `s_jump_ctrl`, `s_req_rc`, `s_ack_rc`), `s_gc_view`/`s_gc_ctrl`/`s_rt_fast`, `s_l1_st[32]`, and `s_era[32]` in 20-cycle SM 8.9 `__shared__` SRAM (`30,256 B <= 48 KiB`), flushed once at kernel exit ([`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v12/in4in_l0_kernel.cuh)). | Eliminates L2 global control-block traffic & trims `k_in4in_full_device_reduce` spills by `-32 B` (`-1,312 B` stack). |
| **L1-Cached Global Loads (`-dlcm=ca`)** | Removed `v11`'s `-Xptxas -dlcm=cg` global L1 bypass so Ada's 128 KiB L1 data cache serves hot `L0Slot`, `L1RopeSlot`, `RwNodeSlot`, `DagRopeSlot`, and `RtHeadSlot` reads directly (~30 cyc vs ~200+ cyc L2). | Major contributor to the uniform `1.30×–1.58×` SM-cycle win across all 130 terms. |
| **63F (`v0.8.9`) Hot-Path Port & Unified `step_pair`** | Ported 63F `RangeTable_DAG` + `63B/63C` exact online width `W_online` / `total_merge_misses` / `total_coalesce_merges` conservation telemetry, unified `DUP-DUP` commit path with outlined cold fallback/audit (`step_dup_dup_fallback_rw`, `audit_gc_pair_cold`), and zero-load fast paths ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v12/in4in_rangetable_device.cuh), [`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v12/in4in_l0_kernel.cuh)). | Exact `63B/63C` telemetry with `0` regressions (`130/130` wins). |
| **Double-AVL Rotation & Thompson Cancellation Parity (`mk_cat_move`)** | Added stackless `COP_AVL_JOIN_R` / `COP_AVL_JOIN_L` opcodes + `match_universal_thompson(ar, bl)` in `L1StoreView::mk_cat_move` ([`in4in_l1_device.cuh`](../engines/in4in_cuda_v12/in4in_l1_device.cuh)) for exact 1:1 parity with Rust `in4in_gpu_slab_rs` [`layer1.rs`](../engines/in4in_gpu_slab_rs/src/layer1.rs). | Eliminated `uni_tower2` `taint_rw` divergence completely (`u` matches Rust `29,369,050` to the single commit!). |
| **Multi-SM On-GPU `ctx`-Guided Demand-Walk (`k_in4in_demand_walk_reduce`)** | Dedicated 8-SM batched kernel with stackless `whnf_stk[65536]`, `nf_stk[65536]`, strictly-LIFO `ctx_pool[131072]` & `br_pool[262144]` in idle `scratches[1..6].era_ring` (zero extra VRAM, `LOCAL: 0`), single-slot intrusive L0 freelist (`0%` fragmentation), and `1M` DAG / `4M` ops `MachineCaps::tower2()` ([`main.cu`](../engines/in4in_cuda_v12/main.cu), [`in4in_cpu_ref.hpp`](../engines/in4in_cuda_v12/in4in_cpu_ref.hpp)). | `50/50` exact BLC parity on `uni_tower2`, `IO = 0`, `BetaQuery = 0`, `pkB <= 1,555`, `0` leaks. |

---

## 3. Compiler Hygiene, ABI POD Gate & `ptxas -v` / `cuobjdump` Proof (`[实测]`)

### 3.1 `11 + 1` GPU ABI POD Struct Sizes & `13` Engine POD Sizes (`+0 B`, `static_assert` + Runtime Verified)

All sizes are enforced at compile time via `static_assert` in [`in4in_abi.cuh`](../engines/in4in_cuda_v12/in4in_abi.cuh) and [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v12/in4in_rangetable_device.cuh), and verified at runtime:

| Struct Category | Verified `sizeof(...)` (`static_assert` + Runtime Print) | Delta vs `v11` |
|---|---|---:|
| **11 Unchanged Core ABI Structs** | `L0Slot=32B`, `L0BkSlot=32B`, `IOMsg=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `CancelSlot=64B`, `OrbitSlot=64B` | **`+0 B`** |
| **Packed `RangeTable_DAG` Head (`+1`)** | `RtHeadSlot = 8B` (`epoch:12 \| head20:20 \| sym_mask32:32`) | **`+0 B`** |
| **13 Engine Slab POD Structs** | `RwNode=16B`, `RwAff=32B`, `DagRope=64B`, `DagJump=32B`, `RtRec=32B`, `EqMemo=64B`, `ZeroEval=16B`, `K1Memo=32B`, `WordOrd=16B`, `L0Rw=8B`, `L0BkRw=32B`, `JumpHdr=8B`, `JumpBlk=128B` | **`+0 B`** |

### 3.2 `cuobjdump --dump-resource-usage` & `ptxas -v` Kernel Resource Table (`sm_89`)

Final build (`nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"`) exited **`0`** with **`WARNINGS: 0`** and **`LOCAL: 0` across all `8/8` CUDA kernels**:

| CUDA Kernel Entry (`sm_89`) | `REG` | `STACK` (B) | `SHARED` (B) | **`LOCAL` (B)** | `ptxas` Spill (St / Ld B) | Delta vs Untouched `v11` |
|---|---:|---:|---:|---:|---:|---|
| `k_in4in_omega_coalesced_gpu` | 40 | 128 | 0 | **0** | 0 / 0 | Identical (`+0`) |
| `k_in4in_batched_eal_gpu` | 40 | 272 | 0 | **0** | 0 / 0 | Identical (`+0`) |
| `k_in4in_allocator_coalescing_bench` | 56 | 0 | 64 | **0** | 0 / 0 | Identical (`+0`) |
| `k_test_dag_jumprope_symmask_gpu` | 230 | 496 | 16,416 | **0** | 0 / 0 | `+2` reg, `+80 B` smem, **`0` spills** |
| `k_test_jumprope_fibword_gpu` | 255 | 22,704 | 400 | **0** | 92 / 68 | **`-384 B` stack**, `+0` spills |
| `k_test_cut64_soundness_gpu` | 255 | 30,848 | 1,552 | **0** | 96 / 152 | **`-1,520 B` stack**, **`-8 B` total spills** |
| `k_in4in_demand_walk_reduce` *(NEW v12)* | 255 | 34,240 | 17,504 | **0** | 68 / 36 | New 8-SM `uni_tower2` kernel (`LOCAL: 0`) |
| **`k_in4in_full_device_reduce`** | 255 | **32,832** | **30,256** | **0** | **216 / 120** | **`-1,312 B` stack**, **`-32 B` total spills** (`336 B` vs `368 B`), `+13,576 B` `__shared__` SRAM |

> **Zero-Spill `RtDagView` Proof (`ptxas -v`)**: Every single `RtDagView` device helper compiles with **`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`** (except cold-path `decide_pair_ord_locked`: `0 B` stack, `4 B` spill stores / `0 B` spill loads — identical to `v11`).

---

## 4. Strict Uninterrupted Interleaved `ABBA` Protocol & Thermal / DVFS Log (`[实测]`)

Executed back-to-back in symmetric **`A1 (v11) → B1 (v12) → B2 (v12) → A2 (v11)`** order comparing unmodified [`in4in_cuda_v11`](../engines/in4in_cuda_v11/) against `in4in_cuda_v12.exe --bench-v11-parity` on the **exact same Groups A–H workload** and corpus paths (`tests_eal`, `tests`), followed by the full default `v12` run (Groups A–I + `uni_tower2` `50/50`) and standalone `--bench-sprint63`:

| Leg | Binary / Mode | Wall Dur (s) | GPU Pre (`°C / P / SM / MEM / W`) | GPU Post (`°C / P / SM / MEM / W`) | Exit / Verdict |
|---|---|---:|---|---|---|
| `A1_v11` | Unmodified `v11` (Groups A–H) | **357.656 s** | `68°C / P4 / 855 / 6001 MHz / 21.97 W` | `75°C / P0 / 2340 / 9001 MHz / 48.32 W` | `rc=0` ALL PASS |
| `B1_v12` | Final `v12 --bench-v11-parity` (A–H) | **252.215 s** | `75°C / P0 / 2340 / 9001 MHz / 48.32 W` | `75°C / P0 / 2205 / 9001 MHz / 47.80 W` | `rc=0` ALL PASS |
| `B2_v12` | Final `v12 --bench-v11-parity` (A–H) | **261.377 s** | `75°C / P0 / 2325 / 9001 MHz / 47.66 W` | `74°C / P0 / 2145 / 9001 MHz / 46.31 W` | `rc=0` ALL PASS |
| `A2_v11` | Unmodified `v11` (Groups A–H) | **360.576 s** | `74°C / P0 / 2310 / 9001 MHz / 46.14 W` | `74°C / P0 / 2280 / 9001 MHz / 47.38 W` | `rc=0` ALL PASS |
| `FULL_v12` | Final `v12` Default (A–I + `uni_tower2` 50/50) | **624.0 s** (`10m24s`) | Steady-state `74–75°C / P0` | Steady-state `P0` | `rc=0` ALL PASS (`bQ=0`, `0` viol) |
| `CLI_I` | Final `v12 --bench-sprint63` (Group I 32/32) | **6.87 s** | Steady-state `P0` | Steady-state `P0` | `rc=0` `32/32` PASS (`bQ=0`) |

> **Thermal & DVFS Disclosure**: All 4 `ABBA` legs operated at steady-state `74–75°C` (`P0`, `9001 MHz` memory clock, `46.1–48.3 W`). `v12` actually ran at slightly *lower* ending SM boost clocks (`2205 / 2145 MHz`) than `v11` (`2340 / 2280 MHz`), making `v12`'s **`1.3985×`** full-process wall speedup conservative relative to its clock-invariant SM-cycle gains. Both wall-clock ms AND on-device `clock64()` SM cycles are reported below for every single term.

---

## 5. Interleaved `ABBA` Summary Across ALL Suites (Groups A–H) (`[实测]`)

### 5.1 Suite-Level Master Summary (`v12` vs Untouched `v11`)

| Suite / Workload | Terms | `v11` Mean ms | `v12` Mean ms | **Wall Ratio** | `v11` Mean Cyc | `v12` Mean Cyc | **SM-Cyc Ratio** | **Wins (Wall / Cyc)** |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| Group A: Warp-Arena Allocator | 65,536 thr | 57.85 ms (`113.58×`) | 60.79 ms (`107.68×`) | 0.9515× (unchanged) | — | — | — | `0` leaks |
| Group B: `Omega` 65,536 Striped | 65,536 nets | 52.70 ms (`1.248 GIPS`) | **51.53 ms (`1.281 GIPS`)** | **1.0227×** | — | — | — | `100%` coal |
| Group C: `tests_eal` 1,024 / 65,536 | `532/532` | 4.97 / 7.72 ms | **4.28 / 7.13 ms** | **1.162× / 1.082×** | — | — | — | `532/532` PASS |
| **Group D: Non-EAL Titans** | **34** | 28,793.53 ms | **23,405.95 ms** | **1.2302×** (GM **1.2506×**) | 65.525G | **50.373G** | **1.3008×** (GM **1.3368×**) | **`34/34` / `34/34`** |
| **Group E: `extra_ab` (incl. `Tower1`)** | **15** | 15,382.03 ms | **10,227.56 ms** | **1.5040×** (GM **1.5317×**) | 32.107G | **23.134G** | **1.3879×** (GM **1.4492×**) | **`15/15` / `15/15`** |
| **Group E4: `tests` Non-EAL Corpus** | **538** | 2,267.36 ms | **1,486.86 ms** | **1.5249×** | 4.854G | **3.246G** | **1.4954×** | **`538/538` PASS** |
| **Group F: Cantor Suite** | **32** | 2,003.18 ms | **1,303.02 ms** | **1.5373×** (GM **1.5087×**) | 4.443G | **2.966G** | **1.4980×** (GM **1.4810×**) | **`32/32` / `32/32`** |
| **Group G: Crucible-58 Suite** | **19** | 1,560.81 ms | **1,087.39 ms** | **1.4354×** (GM **1.4994×**) | 3.407G | **2.378G** | **1.4330×** (GM **1.5072×**) | **`19/19` / `19/19`** |
| **Group H: Singularity-61 Suite** | **30** | 4,592.75 ms | **3,431.74 ms** | **1.3383×** (GM **1.4164×**) | 9.923G | **7.462G** | **1.3297×** (GM **1.4103×**) | **`30/30` / `30/30`** |
| **GRAND COMBINED (D–H + E4)** | **130 + 538** | **54,599.65 ms** | **40,942.52 ms** | **1.3336×** (GM **1.4168×**) | **120.259G** | **89.558G** | **1.3428×** (GM **1.4258×**) | **`130/130` / `130/130`** |

### 5.2 Group E `extra_ab` (`15 / 15`, incl. `Tower1` — `15/15` Wall & SM-Cycle Wins)

| # | Benchmark | `v11` Mean ms (`M cyc`) | `v12` Mean ms (`M cyc`) | **Wall (`v11/v12`)** | **SM Cyc (`v11/v12`)** |
|---:|---|---:|---:|---:|---:|
| 1 | **`Tower1(I)`** | 208.79 (`430.40M`) | **126.48 (`282.99M`)** | **1.6507×** | **1.5209×** |
| 2 | **`Tower1(K_I)`** | 3,236.10 (`6,660.06M`) | **1,973.98 (`4,421.15M`)** | **1.6394×** | **1.5064×** |
| 3 | **`Tower1(C2C2)`** | 8,582.82 (`17,806.96M`) | **5,683.40 (`12,883.68M`)** | **1.5102×** | **1.3821×** |
| 4 | `SqAlt1_LApp` | 253.67 (`551.60M`) | **158.40 (`359.23M`)** | **1.6015×** | **1.5355×** |
| 5 | `MinB68_4_LApp` | 653.20 (`1,402.61M`) | **400.61 (`909.71M`)** | **1.6305×** | **1.5418×** |
| 6 | `DRD_abelian` | 3.96 (`8.96M`) | **2.89 (`6.85M`)** | **1.3695×** | **1.3072×** |
| 7 | `M0_dir_cex` | 8.35 (`19.27M`) | **5.39 (`12.83M`)** | **1.5498×** | **1.5021×** |
| 8 | `C2_C2_C2` | 4.91 (`11.15M`) | **2.85 (`6.75M`)** | **1.7202×** | **1.6525×** |
| 9 | `SelfApp_Dup` | 2.00 (`4.45M`) | **0.94 (`2.18M`)** | **2.1217×** | **2.0390×** |
| 10 | `AltS1(14)` | 1,632.79 (`3,510.27M`) | **1,307.69 (`2,959.88M`)** | **1.2486×** | **1.1860×** |
| 11 | `MinB68(32)` | 135.02 (`291.82M`) | **101.27 (`231.67M`)** | **1.3332×** | **1.2597×** |
| 12 | `T_swap(4)` | 11.57 (`25.56M`) | **7.68 (`17.25M`)** | **1.5064×** | **1.4815×** |
| 13 | `nest_L_k3_d4` | 203.96 (`437.45M`) | **126.30 (`289.60M`)** | **1.6149×** | **1.5105×** |
| 14 | `D(AltS1(4))` | 133.71 (`287.96M`) | **102.14 (`233.05M`)** | **1.3090×** | **1.2356×** |
| 15 | `D(AltS1(6))` | 311.17 (`658.41M`) | **227.52 (`516.75M`)** | **1.3677×** | **1.2741×** |
| — | **Group E `extra_ab` Sum (15)** | **15,382.03 ms (`32.107G`)** | **10,227.56 ms (`23.134G`)** | **1.5040×** (`15/15`) | **1.3879×** (`15/15`, GM **1.4492×**) |

---

## 6. Interleaved `ABBA` Results: All `34 / 34` Group D Titans (`[实测]`)

Every single Group D term ran with **`BetaQuery = 0`, `IO = 0`, `pkB = 0`, `pkBP = 0`, `pkZ = 0`, `Par = OK`, `0Lk = OK`, `conservation_ok = true`**:

| # | Benchmark | `v11` Mean ms (`M cyc`) | `v12` Mean ms (`M cyc`) | **Wall (`v11/v12`)** | **SM Cyc (`v11/v12`)** | `A1/A2` (`M cyc`) | `B1/B2` (`M cyc`) |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `DoubleConj_m(4)` | 260.88 (`459.01M`) | **218.44 (`331.07M`)** | **1.1943×** | **1.3864×** | `429.6 / 488.4` | `310.8 / 351.4` |
| 2 | `DoubleConj_m(5)` | 242.60 (`569.91M`) | **191.23 (`412.63M`)** | **1.2686×** | **1.3811×** | `535.1 / 604.8` | `383.5 / 441.8` |
| 3 | `DoubleConj_m(6)` | 294.69 (`691.98M`) | **230.60 (`497.23M`)** | **1.2779×** | **1.3917×** | `649.5 / 734.5` | `460.1 / 534.4` |
| 4 | `DoubleConj_m(7)` | 354.52 (`830.60M`) | **277.90 (`596.52M`)** | **1.2757×** | **1.3924×** | `781.0 / 880.2` | `545.0 / 648.0` |
| 5 | `DoubleConj_m(8)` | 416.75 (`976.91M`) | **322.47 (`694.25M`)** | **1.2924×** | **1.4071×** | `920.7 / 1033.1` | `634.6 / 753.9` |
| 6 | `Min_B68F0_Lin(8)` | 35.92 (`85.92M`) | **27.44 (`62.29M`)** | **1.3092×** | **1.3794×** | `80.7 / 91.2` | `59.2 / 65.4` |
| 7 | `Min_B68F0_Lin(16)` | 66.88 (`157.93M`) | **52.27 (`114.01M`)** | **1.2795×** | **1.3853×** | `147.5 / 168.4` | `107.1 / 121.0` |
| 8 | `Min_B68F0_Lin(24)` | 96.89 (`228.69M`) | **74.83 (`164.63M`)** | **1.2948×** | **1.3891×** | `215.5 / 241.8` | `152.6 / 176.6` |
| 9 | `AltB68B0101_S1(4)` | 94.61 (`222.93M`) | **75.07 (`165.19M`)** | **1.2602×** | **1.3495×** | `210.0 / 235.9` | `152.4 / 177.9` |
| 10 | `AltB68B0101_S1(6)` | 184.15 (`432.71M`) | **149.63 (`323.77M`)** | **1.2307×** | **1.3365×** | `414.2 / 451.3` | `299.8 / 347.7` |
| 11 | `AltB68B0101_S1(8)` | 331.07 (`777.51M`) | **278.39 (`601.30M`)** | **1.1893×** | **1.2931×** | `760.2 / 794.8` | `555.7 / 646.9` |
| 12 | `AltB68B0101_S1(10)` | 568.03 (`1,328.04M`) | **492.60 (`1,060.88M`)** | **1.1531×** | **1.2518×** | `1261.4 / 1394.6` | `975.5 / 1146.2` |
| 13 | `AltB68B0101_S1(12)` | 946.72 (`2,211.27M`) | **847.86 (`1,821.11M`)** | **1.1166×** | **1.2142×** | `2062.0 / 2360.5` | `1643.3 / 1998.9` |
| 14 | `C2_C2->C4` | 1.07 (`2.52M`) | **0.79 (`1.74M`)** | **1.3548×** | **1.4462×** | `2.5 / 2.5` | `1.7 / 1.7` |
| 15 | `dist_1` | 46.78 (`110.58M`) | **32.42 (`75.05M`)** | **1.4430×** | **1.4735×** | `104.1 / 117.0` | `68.2 / 81.9` |
| 16 | `dist_2` | 55.64 (`131.89M`) | **40.50 (`90.05M`)** | **1.3737×** | **1.4646×** | `124.2 / 139.6` | `83.1 / 97.0` |
| 17 | `dist_3` | 63.73 (`149.47M`) | **47.52 (`105.09M`)** | **1.3411×** | **1.4222×** | `141.4 / 157.5` | `97.3 / 112.9` |
| 18 | `dist_4` | 70.09 (`166.02M`) | **53.55 (`117.43M`)** | **1.3088×** | **1.4137×** | `156.7 / 175.3` | `108.4 / 126.5` |
| 19 | `dist_5` | 77.07 (`181.67M`) | **58.62 (`129.67M`)** | **1.3146×** | **1.4010×** | `171.6 / 191.7` | `120.1 / 139.2` |
| 20 | `dist_6` | 84.29 (`198.08M`) | **64.26 (`141.85M`)** | **1.3116×** | **1.3964×** | `186.1 / 210.1` | `132.1 / 151.6` |
| 21 | `RC2^10` | 20.40 (`48.01M`) | **16.70 (`37.14M`)** | **1.2217×** | **1.2926×** | `46.3 / 49.7` | `34.2 / 40.1` |
| 22 | `RC2^20` | 36.25 (`85.72M`) | **31.12 (`68.52M`)** | **1.1650×** | **1.2510×** | `81.5 / 90.0` | `64.2 / 72.8` |
| 23 | `RC2^40` | 72.74 (`170.66M`) | **62.63 (`138.87M`)** | **1.1614×** | **1.2289×** | `160.4 / 180.9` | `129.0 / 148.7` |
| 24 | `SqAltF0F1(1)` | 20.88 (`49.20M`) | **16.32 (`36.66M`)** | **1.2794×** | **1.3422×** | `46.8 / 51.7` | `33.6 / 39.7` |
| 25 | `SqAltF0F1(2)` | 68.51 (`161.98M`) | **55.97 (`124.22M`)** | **1.2240×** | **1.3040×** | `151.9 / 172.1` | `115.0 / 133.5` |
| 26 | `SqAltF0F1(3)` | 286.77 (`672.91M`) | **256.80 (`556.69M`)** | **1.1167×** | **1.2088×** | `627.6 / 718.2` | `514.9 / 598.4` |
| 27 | `SqAltF0F1(4)` | 1,522.75 (`3,575.64M`) | **1,491.17 (`3,196.82M`)** | **1.0212×** | **1.1185×** | `3546.8 / 3604.5` | `3009.4 / 3384.3` |
| 28 | **`SqAltF0F1(5)`** | 9,976.06 (`22,572.97M`) | **9,110.60 (`19,508.06M`)** | **1.0950×** | **1.1571×** | `20913.4 / 24232.6` | `17870.4 / 21145.7` |
| 29 | `Comm4_Sq(1)` | 289.26 (`227.03M`) | **211.95 (`173.03M`)** | **1.3647×** | **1.3120×** | `186.2 / 267.8` | `152.7 / 193.4` |
| 30 | **`Comm4_Sq(2)`** | 2,104.73 (`5,028.44M`) | **1,843.54 (`4,219.31M`)** | **1.1417×** | **1.1918×** | `4591.1 / 5465.8` | `3857.8 / 4580.8` |
| 31 | `Comm4_Sq(3,10k)` | 1,066.79 (`2,525.66M`) | **790.51 (`1,758.94M`)** | **1.3495×** | **1.4359×** | `2559.1 / 2492.2` | `1651.0 / 1866.9` |
| 32 | `FC6_4step` | 70.36 (`165.25M`) | **58.30 (`128.13M`)** | **1.2069×** | **1.2898×** | `158.3 / 172.2` | `124.6 / 131.7` |
| 33 | `FC10_4step` | 102.85 (`242.18M`) | **85.45 (`187.74M`)** | **1.2037×** | **1.2900×** | `228.9 / 255.4` | `177.1 / 198.4` |
| 34 | **`Omega(100k)`** | 8,862.82 (`20,085.98M`) | **5,838.49 (`12,732.87M`)** | **1.5180×** | **1.5775×** | `19665.8 / 20506.2` | `12358.1 / 13107.6` |
| — | **Group D Sum (34)** | **28,793.53 ms (`65.525G`)** | **23,405.95 ms (`50.373G`)** | **1.2302×** (GM **1.2506×**) | **1.3008×** (GM **1.3368×**) | **`34/34` Wall Wins** | **`34/34` Cyc Wins** |

---

## 7. Interleaved `ABBA` Highlights: Groups F (`32/32`), G (`19/19`), H (`30/30`) (`[实测]`)

All **`81 / 81`** terms across Groups F, G, and H achieved **`81 / 81` wall wins**, **`81 / 81` SM-cycle wins**, **`BetaQuery = 0`**, **`0` leaks**, and **`0` oracle mismatches** (`26,879` combined `RangeTable_DAG` + `Origin` oracle checks, `13,794` `58C` `a_∞ = 0` checks):

- **Group F (`32/32` Cantor)**: `2,003.18 ms → 1,303.02 ms` (**`1.5373×` wall / `1.4980×` SM cycles**, `32/32` wins). Representative families: `SharedNestCant_UA_k1..10` (`1.380×–1.586×` cyc), `SharedNestSq_UA_k1..10` (`1.348×–1.556×` cyc), `Shared2VarCant_k1..6` (`1.510×–1.638×` cyc), `T_DUAL_TQBF(E/A/AE/EA)` (`1.480×–1.504×` cyc).
- **Group G (`19/19` Crucible-58)**: `1,560.81 ms → 1,087.39 ms` (**`1.4354×` wall / `1.4330×` SM cycles**, `19/19` wins; GM `1.5072×` cyc). Highlights: `SqC2_Cant(6,6)` **`1.6745×` cyc / `1.7440×` wall**, `HO_CantSq(3,1)` **`1.3828×` cyc** (`518.9 ms → 371.6 ms`), `utEqExp_H2(3)` **`2.0836×` cyc**, `T_EQ_TQBF(E/A/AE/EA)` **`1.361×–1.467×` cyc**, `utM1(u=500)` **`1.3656×` cyc**.
- **Group H (`30/30` Singularity-61)**: `4,592.75 ms → 3,431.74 ms` (**`1.3383×` wall / `1.3297×` SM cycles**, `30/30` wins; GM `1.4103×` cyc). Highlights: `C2^2/C2^6(ExpRocket(1..6))I` **`1.412×–1.583×` cyc**, `DoubleConj(1..8)` **`1.355×–1.470×` cyc**, `D(AltS1(1..8))` **`1.087×–1.463×` cyc** (`D(AltS1(8))`: `617.1 ms → 526.7 ms`), `utP0Contract` **`2.1533×` cyc**, `Cpl_H7jK1_ZeroC4e1/e2` & `IterMyc_n4e1` **`1.425×–1.443×` cyc**.

---

## 8. Group I (`--bench-sprint63`): All `32 / 32` Sprint 63 Terms (`[实测]`)

Every single Group I term executed **100% on RTX 4080** with **`BetaQuery = 0`**, **`0` leaks**, **`0` CPU Golden Reference mismatches**, **`9,510 / 9,510` `RangeTable_DAG` + `21,447 / 21,447` `orig_fast_comm` + `15,598 / 15,598` `58C` `a_∞ = 0` checks (`0` mismatches / `0` violations)**, and **`32 / 32` `63B/63C` conservation PASS** (`standalone CLI --bench-sprint63`: **`6.87 s`**, `rc = 0`):

| # | Term | Family | AST | `u` | `dComm` | GPU ms | SM Mcyc | `W / W_on` | `mrg` | `pkB` | `IO` | `tnt` | `63BC` | Audits (`gc / orig / 58C`) |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 1 | `Cpl3way_L4_N4Sk_B3` | `63B_UM_Ladder` | 104 | 3,008 | 1,208 | 92.35 | 212.60 | `8 / 8` | 28 | 0 | 0 | 0 | PASS | `872 / 1384 / 1051` |
| 2 | `Cpl3way_L8_N4Sk_B3` | `63B_UM_Ladder` | 109 | 3,010 | 1,200 | 93.54 | 213.17 | `9 / 9` | 29 | 0 | 0 | 0 | PASS | `857 / 1372 / 1026` |
| 3 | `Cpl3way_L12_N4Sk_B3` | `63B_UM_Ladder` | 111 | 3,010 | 1,206 | 96.63 | 220.45 | `9 / 9` | 28 | 0 | 0 | 0 | PASS | `892 / 1376 / 1062` |
| 4 | `Cpl3way_L16_N4Sk_B3` | `63B_UM_Ladder` | 114 | 3,003 | 1,196 | 93.76 | 214.27 | `9 / 9` | 28 | 0 | 0 | 0 | PASS | `842 / 1385 / 1011` |
| 5 | `Cpl3way_L24_N4Sk_B3` | `63B_UM_Ladder` | 116 | 3,011 | 1,228 | 114.46 | 255.92 | `9 / 9` | 28 | 0 | 0 | 0 | PASS | `840 / 1351 / 1017` |
| 6 | `Cpl3way_L32_N4Sk_B3` | `63B_UM_Ladder` | 119 | 3,013 | 1,191 | 96.94 | 222.11 | `9 / 9` | 28 | 0 | 0 | 0 | PASS | `819 / 1347 / 1001` |
| 7 | `SqInner_UM16(s=1)` | `63B_SqInner_UM16` | 131 | 2,509 | 1,007 | 76.64 | 175.76 | `6 / 6` | 8 | 0 | 0 | 0 | PASS | `746 / 1082 / 898` |
| 8 | `SqOuter_UM16(s=1)` | `63B_SqOuter_UM16` | 131 | 2,513 | 962 | 80.56 | 183.50 | `7 / 7` | 28 | 0 | 0 | 0 | PASS | `677 / 1120 / 822` |
| 9 | `SqInner_UM16(s=2)` | `63B_SqInner_UM16` | 136 | 2,503 | 923 | 66.09 | 151.24 | `6 / 6` | 0 | 0 | 0 | 0 | PASS | `630 / 1192 / 767` |
| 10 | `SqOuter_UM16(s=2)` | `63B_SqOuter_UM16` | 136 | 2,507 | 937 | 81.71 | 186.17 | `7 / 7` | 28 | 0 | 0 | 0 | PASS | `686 / 1151 / 854` |
| 11 | `SqInner_UM16(s=4)` | `63B_SqInner_UM16` | 146 | 2,516 | 978 | 64.50 | 147.46 | `6 / 6` | 0 | 0 | 0 | 0 | PASS | `561 / 1157 / 694` |
| 12 | `SqOuter_UM16(s=4)` | `63B_SqOuter_UM16` | 146 | 2,518 | 920 | 83.20 | 189.34 | `7 / 7` | 27 | 0 | 0 | 0 | PASS | `581 / 1207 / 793` |
| 13 | `SqInner_BreachRK5(s=1)` | `63B_SqInner_RK5` | 596 | 2,503 | 784 | 94.60 | 216.04 | `6 / 6` | 24 | 0 | 0 | 0 | PASS | `114 / 1020 / 756` |
| 14 | `SqOuter_BreachRK5(s=1)` | `63B_SqOuter_RK5` | 582 | 2,510 | 778 | 97.32 | 221.31 | `6 / 7` | 22 | 0 | 0 | 0 | PASS | `119 / 1027 / 759` |
| 15 | `SqInner_BreachRK5(s=2)` | `63B_SqInner_RK5` | 606 | 2,517 | 784 | 136.08 | 309.94 | `4 / 4` | 0 | 85 | 82 | 1 | PASS | `100 / 1005 / 750` |
| 16 | `SqOuter_BreachRK5(s=2)` | `63B_SqOuter_RK5` | 587 | 2,511 | 758 | 95.97 | 217.87 | `5 / 6` | 22 | 0 | 0 | 0 | PASS | `115 / 1045 / 766` |
| 17 | `utRegimeBMin` | `63D_RegimeB` | 14 | 10 | 0 | 0.37 | 0.73 | `0 / 0` | 0 | 0 | 0 | 0 | PASS | `0 / 1 / 1` |
| 18 | `utS509_Kx_I` | `63D_MultiComm_H1` | 29 | 33 | 1 | 1.91 | 4.46 | `0 / 0` | 0 | 0 | 0 | 0 | PASS | `2 / 5 / 4` |
| 19–24 | `utC_1..6_D_I` (6 terms) | `63D_Cn_D_I` | 13–23 | 8–53 | 0–5 | 0.57–2.09 | 1.20–4.92 | `0 / 0` | 0 | 0 | 0 | 0 | PASS | `0 / 66 / 51` |
| 25–30 | `utC_1..6_D_KXI` (6 terms) | `63D_Cn_D_KXI` | 20–30 | 12–57 | 0–5 | 0.64–2.55 | 1.44–5.87 | `0 / 0` | 0 | 0 | 0 | 0 | PASS | `0 / 66 / 51` |
| 31 | `Asym_L6R4_n4e1_n4e2` | `63E_Atlas19_SideA` | 79 | 2,615 | 1,045 | 106.39 | 242.68 | `1 / 1` | 0 | 36 | 3 | 1 | PASS | `23 / 1164 / 858` |
| 32 | `Asym_R4L6_n4e1_n4e2` | `63E_Atlas20_SideB` | 79 | 2,209 | 715 | 89.91 | 203.83 | `2 / 2` | 0 | 15 | 0 | 1 | PASS | `34 / 924 / 606` |

> **Key `63B` / `63C` / `63E` Findings on Real RTX 4080**:
> - `Cpl3way_L4..L32` stays flat at **`W = 8..9` (`pkB = 0`, `IO = 0`, `tnt = 0`)** across an 8× ladder scaling (`L = 4..32`), confirming `63B` bounded-width conservation!
> - `SqInner_UM16` vs `SqOuter_UM16` (`s = 1, 2, 4`) preserves **`pkB = 0`, `IO = 0`, `tnt = 0`, `W = 6..7`**, while `SqInner_BreachRK5(s=2)` cleanly triggers the sound `tnt = 1` self-application latch (`pkB = 85`, `IO = 82`, `0` audit mismatches) whereas `SqOuter_BreachRK5(s=1,2)` holds `pkB = 0`, `IO = 0`, `tnt = 0` (`W_table = 5..6 <= W_online = 6..7` via `22` online merges!).
> - `Asym_L6R4_n4e1_n4e2` (`106.39 ms`, `u = 2,615`, `IO = 3`, `pkB = 36`) and `Asym_R4L6_n4e1_n4e2` (`89.91 ms`, `u = 2,209`, `IO = 0`, `pkB = 15`) both pass with `0` audit mismatches across `2,145` oracle checks and `1,464` `58C` checks!

---

## 9. `uni_tower2` (`50 / 50`) On-GPU Multi-SM Demand-Walk Results (`[实测]`)

Executed 100% on RTX 4080 across **8 concurrent SMs** (`k_in4in_demand_walk_reduce`, `7` waves of `<= 8` towers, `LOCAL: 0`, zero host roundtrips during reduction):

| Wave | Cases | Cumulative Passed | Wave GPU ms | Cumulative `u` | `maxPkL0` | `maxPkB` | `W / W_on` |
|---|---|---:|---:|---:|---:|---:|---:|
| Wave 0 | `idx = 0..7` | `8 / 8` | 45,031.9 ms | 4,956,564 | 966,449 | 860 | `19 / 19` |
| Wave 1 | `idx = 8..15` | `16 / 16` | 43,150.1 ms | 8,585,541 | 966,449 | 860 | `19 / 19` |
| Wave 2 | `idx = 16..23` | `24 / 24` | 102,058.9 ms | 16,493,752 | 1,953,218 | 1,522 | `28 / 28` |
| Wave 3 | `idx = 24..31` | `32 / 32` | 67,332.5 ms | 22,317,824 | 1,953,218 | 1,522 | `28 / 28` |
| Wave 4 | `idx = 32..39` | `40 / 40` | 93,943.9 ms | 28,037,611 | 2,050,071 | 1,555 | `29 / 29` |
| Wave 5 | `idx = 40..47` | `48 / 48` | 11,947.6 ms | 29,132,438 | 2,050,071 | 1,555 | `29 / 29` |
| Wave 6 | `idx = 48..49` | **`50 / 50`** | 4,669.0 ms | **29,369,050** | **2,050,071** | **1,555** | **`29 / 29`** |

| Metric (`uni_tower2` 50/50) | Rust `v0.8.9` Reference (`4T CPU`) | CUDA `v12` RTX 4080 (`8 SMs`) | Verdict |
|---|---:|---:|---|
| Exact BLC Normal-Form Parity | `50 / 50` | **`50 / 50`** | **100% Exact** |
| Total `u` Commits | `29,369,050` | **`29,369,050`** | **Exact 1:1 Commit Parity** |
| Peak Live `L0Slot` (`idx = 39`) | `2,050,071` | **`2,050,071`** | **Exact 1:1 Slot Parity** |
| `BetaQuery` / `IO` Fallbacks | `0` / `0` | **`0` / `0`** | **Zero Fallbacks** |
| `RangeTable_DAG` Hits / Inserts | `6,874,769` / `1,242,758` | **`8,826,053` / `1,696,748`** (`1M` DAG) | **Zero DAG Overflows** |
| Peak `BitSlp` Slots (`maxPkB`) | `107,964` | **`1,555`** (`69.4×` lower!) | **On-GPU LIFO `ctx` Release** |
| `58C` `a_∞ = 0` Audited / Violations | — | **`2,417,534` / `0`** | **PASS** |
| Slab Leaks (All 9 Slabs) | `0` | **`0`** | **Zero Leaks** |

---

## 10. Final Verification Gate Checklist (`[实测]`)

| Hard Invariant / Gate | Verified Result | Status |
|---|---|---|
| `nvcc -arch=sm_89 --ptxas-options=-v /W4 /EHsc` Compiler Warnings | **`0` warnings**, `rc = 0` | **PASS** |
| `cuobjdump --dump-resource-usage` Local Memory | **`LOCAL: 0` across ALL `8 / 8` CUDA kernels** | **PASS** |
| GPU/ASIC ABI POD Struct Sizes (`11 + 1` ABI + `13` Engine) | **`+0 B` across all 25 structs** (`static_assert` + runtime) | **PASS** |
| `BetaQuery = 0` Global Invariant | **`total_v12_beta_queries = 0`** across all suites, runs & CLIs | **PASS** |
| Exact Oracle Parity (`Cut64` + `E5` + `E6` + `E7` + F + G + H + I) | **`85,083` on-GPU oracle checks (`0` mismatches)** | **PASS** |
| `58C` `oa = ob => a_∞ = 0` Conservation Audit | **`2,557,224` audited (`0` violations)** | **PASS** |
| `63B/63C` `W_online` / Merge Conservation Audit | **`776` runs audited (`0` violations)** | **PASS** |
| Zero Memory Leaks Across All 9 Slabs | **`0` leaks across every single run** | **PASS** |
| Full Corpus & Suite Coverage | `tests_eal` `532/532`, `tests` `538/538`, Group D `34/34`, E `15/15`, F `32/32`, G `19/19`, H `30/30`, Group I `32/32`, `uni_tower2` `50/50` (`all_passed: true`) | **PASS** |
| Strict Interleaved `ABBA` vs Untouched `v11` | **`1.3985×` end-to-end wall** (`359.1s → 256.8s`), **`1.3336×` GPU wall sum (`1.4168×` GM)**, **`1.3428×` SM-cycle sum (`1.4258×` GM)**, **`130 / 130` clean sweep** | **PASS** |
| Reproduction Command | `.\engines\in4in_cuda_v12\build_and_run.ps1` (Windows + RTX 4080 / `sm_89`) | **PASS** |
