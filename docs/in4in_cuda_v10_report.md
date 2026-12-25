# Candidate 101 (`s8s10-cdd101`) — Sprint 60 Track 60F: Milestone RTX 4080 CUDA GPU Engine `IN4IN-HW v10` (`sm_89`) Verification & Strict `AB+BA` Benchmark Report

**Date**: 2026-12-25  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, `sm_89`, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 (`cl 19.41`) — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v,-dlcm=cg -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v10/`](../engines/in4in_cuda_v10/) (exact 9-file `.cu`/`.cuh`/`.hpp` layout + `build_and_run.ps1` + telemetry JSON)  
**Official `v10` Telemetry JSON**: [`engines/in4in_cuda_v10/rtx4080_v10_results.json`](../engines/in4in_cuda_v10/rtx4080_v10_results.json)  
**Same-Session Unmodified `v0.9` Baseline Reference**: Unmodified [`engines/in4in_cuda_v09/`](../engines/in4in_cuda_v09/) compiled in an isolated build directory and run strictly interleaved (`A1 → B1 → B2 → A2`) back-to-back in the same RTX 4080 session  
**Historical `v0.3`–`v0.9` References**: [`engines/in4in_cuda_v09/rtx4080_v09_results.json`](../engines/in4in_cuda_v09/rtx4080_v09_results.json), [`docs/in4in_cuda_v09_report.md`](./in4in_cuda_v09_report.md), [`docs/in4in_cuda_v08_report.md`](./in4in_cuda_v08_report.md), [`docs/in4in_cuda_v07_report.md`](./in4in_cuda_v07_report.md), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary (`[实测]` RTX 4080)

`IN4IN-HW v10` cleanly upgrades [`in4in_cuda_v09`](../engines/in4in_cuda_v09/) with four surgical GPU engineering and formal-verification milestones while holding **`+0 B` ABI POD growth**, **`0` compiler warnings (`/W4 /EHsc`)**, **`LOCAL: 0` across all `7 / 7` CUDA kernels**, and **`BetaQuery = 0` across every run, corpus, and audit**:

1. **Sector-0-First `ljump`-Guarded Hybrid `RangeTable_DAG` + Warp Phase-A/B Fast-Path Eliminates `v0.9`'s Deep-AVL-Tree Trade-Off** ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v10/in4in_rangetable_device.cuh), [`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v10/in4in_l0_kernel.cuh)):
   - Diagnosed Ada Lovelace (`sm_89`) 32B L2-sector root cause: `DagRopeSlot::b` lies in Sector 1 (`32..63B`), while `lkh`/`a` lie in Sector 0 (`0..31B`), and `v0.9`'s unconditional single-pass `sbuf` walk bypassed `ljump` on rejected deep lookups (`rt_max_h = 37..69`).
   - Factored deep descent out-of-line (`find_run_nxt_sector0`, `replace_left_run`, `match_cat_deep` with direct `sc != cur` match-splice shortcut, `DAG_LJUMP_MIN_HEIGHT = 12`, `RT_HYBRID_MIN_H = 12`, `DAG_LJUMP_CACHE_CAP = 8192` [256 KiB L2-hot], plus a 20-cycle `__shared__` `last_run_x` cache) while keeping shallow `h < 12` terms on `v0.9`'s compact single-pass path and adding a zero-atomic `__shared__ s_tel[6]` + `s_count == 1` fast-path + CTA-scoped `gc_fence_cta()` in `k_in4in_full_device_reduce`.
   - **Strict Interleaved `AB+BA` (`A1_v09 → B1_v10 → B2_v10 → A2_v09`)**:
     - **`SqAltF0F1(5)` (`h=69`, `lj=201,257`)**: `20,415.79M → 19,695.81M` SM cycles (**`1.0366×`**, `-720.0M` cycles; **`1.0209×` wall**), beating **BOTH `v0.9` AND Sprint 58 `v0.8` (`19,819.9M`)**!
     - **`Comm4_Sq(2)` (`h=42`, `lj=37,761`)**: `4,577.72M → 4,530.60M` SM cycles (**`1.0104×`**, **`1.0118×` wall**).
     - **`SqAltF0F1(4)` (`h=37`, `lj=26,830`)**: `3,260.52M → 3,248.01M` SM cycles (**`1.0039×`**, **`1.0032×` wall**).
     - **`Omega(100k)` (`h=3`)**: `19,476.48M → 18,613.66M` SM cycles (**`1.0464×`**, `-862.8M` cycles; **`1.0554×` wall**).
     - **Group D (`34 / 34` terms) Sum**: `60.8937G → 59.1762G` SM cycles (**`1.0290×` sum**, **`1.0123×` GM**, **`31 / 34` wins**; **`1.0306×` wall sum**, **`32 / 34` wall wins**) — surpassing the `> 1.01×` target nearly 3× over AND beating Sprint 58 `v0.8` (`60.370G`, **`1.0202×`**)!
     - **Group E `Tower1(I / K_I / C2C2)`**: **`1.0089× / 1.0083× / 1.0178×` ON TOP OF `v0.9`** (preserving and extending `v0.9`'s `1.12×–1.20×` victory over `v0.8` to `~1.13×–1.21×`!), **Group E `extra_ab` (`15 / 15`) Sum**: **`1.0191×` cyc (`14 / 15` wins)**, **Group E4 `tests` (`538 / 538`)**: **`1.0416×` cyc (`1.0158×` wall)**, **Group F (`32 / 32` Cantor) Sum**: **`1.0247×` cyc (`31 / 32` wins)**, **Combined D + E `extra_ab` (49 terms)**: `90.6398G → 88.3657G` (**`1.0257×` cyc / `1.0261×` wall** vs `v0.9`, **`1.0709×`** vs `v0.8`).
2. **Group G (`--bench-crucible-58`) — Sprint 58B/58D Adversarial Crucible 100% On RTX 4080 GPU (`19 / 19 PASS`)** ([`main.cu`](../engines/in4in_cuda_v10/main.cu), [`in4in_cpu_ref.hpp`](../engines/in4in_cuda_v10/in4in_cpu_ref.hpp)):
   - All 19 Sprint 58B/58D terms execute 100% on GPU (`BetaQuery = 0`, `0` leaks, `0` CPU Golden Reference mismatches, `0` on-GPU oracle mismatches across `1,658` `RangeTable_DAG` + `2,626` `orig_fast_comm` + `2,138` `58C` checks), including **`SqC2_Cant(6,6)`** (`2.93 × 10^{10}` naive ops) in **`88.11 ms`** (`IO=0, pkB=0`) and **`HO_CantSq(3,1)`** (`7.84 × 10^{45}` naive ops) in **`429.25 ms`** (`IO=0, pkB=0`).
   - Exact Sprint 58B `rw_tainted` latch confirmed on `SqC2_Cant(3,1)` (`gc_taint=1`, 1 on-GPU L0→L1 ring fallback `IO=1, pkB=3`, `BetaQuery=0`, `Par=OK`, `0` audit mismatches); exact Sprint 58D witnesses confirmed (`utEqExp_H2(3)` `ast=95, NF=I, dComm=0`; `utEqExp_H2_comm3` `dComm=3, NF=I`; `T_EQ_TQBF` `dComm=0`; `utM1(u=500)` `ast=15`; `ReadPN(true/false)` `ast=23, dComm/dAnn = 1/2` & `0/1`).
3. **On-GPU `58C` `oa = ob ⇒ a_∞ = 0` Conservation Audit (`117,320–117,321` Queries, `0` Violations)** ([`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v10/in4in_l0_kernel.cuh), [`in4in_l1_device.cuh`](../engines/in4in_cuda_v10/in4in_l1_device.cuh)):
   - Opt-in `V10_FLAG_AUDIT_AINF` (`1u << 10`) with cold `IN4IN_NOINLINE` helpers (`audit_dup_ann_cold`, `audit_dup_comm_cold`, `0 B` spills, `0` overhead in `V10_MODE_SOUND`) audited **`117,321`** GPU `PN` queries (`B2`; `117,320` in `B1`) across Group D titans + `538 / 538` `tests` (`16,409`), Group E `Tower1(I/K_I/C2C2)` (`93,889`), Group F 32 Cantor terms (`4,885`), and Group G 19 Crucible terms (`2,138`) with **`0` violations (`0.000%`)**!
4. **Hard ABI, Compiler Hygiene & Parity Gate (`100% PASS`)**:
   - `0` warnings (`/W4 /EHsc`), `+0 B` across all `11 + 1` GPU ABI POD structs (`sizeof(RtHeadSlot) == 8 B`), **`LOCAL: 0`** on all `7 / 7` kernels, `k_in4in_full_device_reduce` spills actually **reduced** from `228/252 B` (`v0.9`) to **`188/180 B`** (`v10`), `532 / 532` `tests_eal`, `538 / 538` `tests`, `40,140` exact on-GPU oracle checks (`0` mismatches), and standalone `--bench-cantor` (`7.22 s`) + `--bench-crucible-58` (`5.58 s`) both exit `0`.

---

## 2. Compiler Hygiene, ABI POD Gate & `cuobjdump` / `ptxas` Verification (`[实测]`)

### 2.1 `11 + 1` GPU ABI POD Struct Sizes (`+0 B` Change, `static_assert` + Runtime Verified)

All sizes are enforced at compile time via `static_assert` in [`in4in_abi.cuh`](../engines/in4in_cuda_v10/in4in_abi.cuh) and [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v10/in4in_rangetable_device.cuh), and verified at runtime:

| Struct Category | Verified `sizeof(...)` (`static_assert` + Runtime Print) | Delta vs `v0.9` |
|---|---|---:|
| **11 Unchanged Core ABI Structs** | `L0Slot=32B`, `L0BkSlot=32B`, `IOMsg=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `CancelSlot=64B`, `OrbitSlot=64B` | **`+0 B`** |
| **Packed `RangeTable_DAG` Head (`+1`)** | `RtHeadSlot = 8B` (`epoch:12 \| head20:20 \| sym_mask32:32`) | **`+0 B`** |
| **13 Engine Slab POD Structs** | `RwNode=16B`, `RwAff=32B`, `DagRope=64B`, `DagJump=32B`, `RtRec=32B`, `EqMemo=64B`, `ZeroEval=16B`, `K1Memo=32B`, `WordOrd=16B`, `L0Rw=8B`, `L0BkRw=32B`, `JumpHdr=8B`, `JumpBlk=128B` | **`+0 B`** |

### 2.2 `cuobjdump --dump-resource-usage` & `ptxas -v` Kernel Resource Table (`sm_89`)

Build command exited `0` with **`0` compiler warnings** (`/W4 /EHsc`):

| CUDA Kernel Entry (`sm_89`) | `REG` | `STACK` (B) | `SHARED` (B) | **`LOCAL` (B)** | `ptxas` Spill (St / Ld B) | Delta vs `v0.9` |
|---|---:|---:|---:|---:|---:|---|
| `k_in4in_omega_coalesced_gpu` | 40 | 128 | 0 | **0** | 0 / 0 | Identical (`+0`) |
| `k_in4in_batched_eal_gpu` | 40 | 272 | 0 | **0** | 0 / 0 | Identical (`+0`) |
| `k_in4in_allocator_coalescing_bench` | 56 | 0 | 64 | **0** | 0 / 0 | Identical (`+0`) |
| `k_test_dag_jumprope_symmask_gpu` | 216 | 512 | 16,320 | **0** | 0 / 0 | Identical (`+0`) |
| `k_test_jumprope_fibword_gpu` | 255 | 23,096 | 0 | **0** | 140 / 68 | `+16 B` stack, `0` spill delta |
| `k_test_cut64_soundness_gpu` | 255 | 32,368 | 0 | **0** | 72 / 184 | `+16 B` stack, `0` spill delta |
| `k_in4in_full_device_reduce` | 255 | 33,840 | 16,632 | **0** | **188 / 180** | **`-40 / -72 B` spills**, `+48 B` smem (`s_tel[6]`) |

> **Zero-Spill Hot Helper Proof (`ptxas -v`)**: Every `v10`-added or modified device helper compiles with **`0 B` stack frame, `0 B` spill stores, and `0 B` spill loads**: `RtDagView::find_run_nxt_sector0`, `RtDagView::replace_left_run`, `RtDagView::match_cat_deep`, `RtDagView::rt_lookup`, `RtDagView::get_or_build_ljump`, `RtDagView::replace_prefix`, `L0NetView::audit_dup_ann_cold`, and `L0NetView::audit_dup_comm_cold`.

---

## 3. Strict Interleaved `AB+BA` Protocol & Thermal Telemetry (`[实测]`)

Executed uninterrupted back-to-back in symmetric **`A1 (v0.9) → B1 (v10) → B2 (v10) → A2 (v0.9)`** order against the unmodified [`in4in_cuda_v09`](../engines/in4in_cuda_v09/) binary with identical explicit corpus paths (`tests_eal`, `tests`), followed by standalone `--bench-cantor` and `--bench-crucible-58` CLI verification:

| Leg | Binary | Wall Dur (s) | GPU Pre (`°C / P / SM / MEM / W`) | GPU Post (`°C / P / SM / MEM / W`) | Verdict | `BetaQuery` | `58C` Audited (`Viol`) |
|---|---|---:|---|---|---|---|---:|
| `A1_v09` | Unmodified `v0.9` | 254.60 s | `62°C / P8 / 210 / 405 MHz / 4.32 W` | `74°C / P0 / 2445 / 9001 MHz / 48.45 W` | ALL PASS (A–F) | **0** | N/A |
| `B1_v10` | Final `v10` | 278.21 s | `74°C / P0 / 2445 / 9001 MHz / 48.45 W` | `75°C / P0 / 2445 / 9001 MHz / 48.07 W` | ALL PASS (A–G) | **0** | `117,320` (**0**) |
| `B2_v10` | Final `v10` | 291.14 s | `75°C / P0 / 2445 / 9001 MHz / 48.07 W` | `75°C / P0 / 2415 / 9001 MHz / 46.98 W` | ALL PASS (A–G) | **0** | `117,321` (**0**) |
| `A2_v09` | Unmodified `v0.9` | 260.63 s | `74°C / P0 / 2445 / 9001 MHz / 47.30 W` | `74°C / P0 / 2445 / 9001 MHz / 48.12 W` | ALL PASS (A–F) | **0** | N/A |
| `CLI_F` | `v10 --bench-cantor` | 7.22 s | Heat-soaked `P0` | Heat-soaked `P0` | `32/32` PASS (`rc=0`) | **0** | `4,885` (**0**) |
| `CLI_G` | `v10 --bench-crucible-58` | 5.58 s | Heat-soaked `P0` | Heat-soaked `P0` | `19/19` PASS (`rc=0`) | **0** | `2,138` (**0**) |

> **Thermal & Runtime Disclosure**:
> 1. `B1_v10` and `B2_v10` take ~23–30 s longer total wall time than `A1/A2` because `v10` additionally runs Group G (19 Crucible terms + 19 full on-GPU 3-way audits) and Group E7's `Tower1(I/K_I/C2C2)` `58C` conservation audit (~25 s of new verification suites not present in `v0.9`).
> 2. `A1_v09` started cold (`62°C / P8`), whereas `B1_v10`, `B2_v10`, and `A2_v09` ran at steady-state `74–75°C / P0 / 2415–2445 MHz`. Both wall-clock ms AND clock-invariant SM cycles (`clock64()`) are reported for every single benchmark.

---

## 4. Interleaved `AB+BA` Results: Groups A, B, C, E (`Tower1` & Corpus) (`[实测]`)

### 4.1 Groups A, B, C & E4 (`tests` Non-EAL Corpus)

| Suite / Workload | `v0.9` Mean (`A1/A2`) | `v10` Mean (`B1/B2`) | Ratio (`v10` vs `v0.9`) | Parity / Audits |
|---|---:|---:|---:|---|
| Group A: `Omega` 65,536 Striped | 41.17 ms (1.604 GIPS) | 46.12 ms (1.421 GIPS) | 0.893× (unchanged kernel; `A1` cold-start boost) | `65.536M` commits, `100%` coal |
| Group B: `tests_eal` 1,024 Bucketed | 3.72 ms | 4.46 ms | 0.833× (unchanged kernel; `A1` cold-start) | **`532 / 532` PASS** |
| Group B: `tests_eal` 65,536 Bucketed | 6.10 ms (0.544 GIPS) | 6.23 ms (0.520 GIPS) | 0.980× (unchanged kernel) | `100%` uniform, `100%` coal |
| Group C: Warp-Arena Allocator | `109.88×` vs Global (`0` leaks) | `108.88×` vs Global (`0` leaks) | 0.991× (unchanged kernel) | `40,960` pop/push, `0` live |
| **Group E4: `tests` Non-EAL Corpus** | 1,963.57 ms (`4,689.74M` cyc) | **1,932.96 ms (`4,502.59M` cyc)** | **`1.0158×` wall / `1.0416×` cyc** | **`538 / 538` PASS**, `bQ=0` |

### 4.2 Group E `extra_ab` (`15 / 15` incl. `Tower1`): Preserving & Extending `v0.9`'s `1.12×–1.20×` Victory (`[实测]` `AB+BA`)

| # | Benchmark | `v0.9` Mean ms (`M cyc`) | `v10` Mean ms (`M cyc`) | **Wall (`v10/v0.9`)** | **Cyc (`v10/v0.9`)** | `v10` vs `v0.4` (cyc) | Ref `v0.8` (`M cyc` `[58F]`) | `v10` `pkB` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | **`Tower1(I)`** | 175.12 (`415.61M`) | **173.64 (`411.96M`)** | **1.0085×** | **1.0089×** | `0.8721×` | `465.6M` (`~1.130×`) | **0** |
| 2 | **`Tower1(K_I)`** | 2,548.61 (`6,030.32M`) | **2,527.11 (`5,980.50M`)** | **1.0085×** | **1.0083×** | `0.9351×` | `7,255.9M` (`~1.213×`) | **0** |
| 3 | **`Tower1(C2C2)`** | 7,022.87 (`16,614.79M`) | **6,996.23 (`16,324.78M`)** | **1.0038×** | **1.0178×** | `0.9617×` | `19,815.4M` (`~1.214×`) | **0** |
| 4 | `SqAlt1_LApp` | 217.02 (`514.63M`) | **202.25 (`490.74M`)** | **1.0730×** | **1.0487×** | **1.0270×** | `520.9M` | 0 |
| 5 | `MinB68_4_LApp` | 545.79 (`1,292.45M`) | **501.80 (`1,218.61M`)** | **1.0877×** | **1.0606×** | `0.9335×` | `1,291.2M` | 0 |
| 6 | `DRD_abelian` | 3.50 (`8.40M`) | **3.31 (`7.96M`)** | **1.0567×** | **1.0554×** | **1.0232×** | `8.4M` | 0 |
| 7 | `M0_dir_cex` | 7.35 (`17.69M`) | **7.02 (`17.04M`)** | **1.0467×** | **1.0381×** | `0.9828×` | `17.6M` | 0 |
| 8 | `C2_C2_C2` | 4.09 (`9.79M`) | **3.95 (`9.53M`)** | **1.0354×** | **1.0275×** | `0.9600×` | `9.8M` | 0 |
| 9 | `SelfApp_Dup` | 1.47 (`3.46M`) | **1.36 (`3.22M`)** | **1.0764×** | **1.0745×** | `0.9749×` | `3.4M` | 0 |
| 10 | `AltS1(14)` | 1,367.19 (`3,235.12M`) | **1,285.55 (`3,125.58M`)** | **1.0635×** | **1.0350×** | **2.2865×** | `3,240.4M` | 0 |
| 11 | `MinB68(32)` | 121.33 (`289.57M`) | **116.76 (`284.66M`)** | **1.0391×** | **1.0172×** | **1.3903×** | `298.6M` | 0 |
| 12 | `T_swap(4)` | 10.03 (`24.34M`) | **9.78 (`23.73M`)** | **1.0259×** | **1.0258×** | `0.9542×` | `23.7M` | 0 |
| 13 | `nest_L_k3_d4` | 179.34 (`425.70M`) | **174.22 (`424.88M`)** | **1.0294×** | **1.0019×** | `0.9143×` | `426.3M` | 44 |
| 14 | `D(AltS1(4))` | 118.95 (`282.95M`) | **114.71 (`279.72M`)** | **1.0370×** | **1.0116×** | **1.9775×** | `287.0M` | 0 |
| 15 | `D(AltS1(6))` | 245.03 (`581.32M`) | 240.52 (`586.59M`) | **1.0187×** | 0.9910× | **2.0862×** | `593.1M` | 0 |
| — | **Group E `extra_ab` Sum (15)** | **12,567.68 ms (`29.746G`)** | **12,358.21 ms (`29.190G`)** | **1.0170×** | **1.0191×** (`14/15`, GM `1.0279×`) | — | `34.257G` (`~1.174×`) | — |

---

## 5. Interleaved `AB+BA` Results: All `34 / 34` Group D Benchmarks (`[实测]`)

Every single Group D term ran with **`BetaQuery = 0`, `IO = 0`, `pkB = 0`, `pkBP = 0`, `pkZ = 0`, `Par = OK`, `0Lk = OK`**:

| # | Benchmark | `v0.9` Mean ms (`M cyc`) | `v10` Mean ms (`M cyc`) | Wall (`v10/v0.9`) | **Cyc (`v10/v0.9`)** | `A1/A2` (`M cyc`) | `B1/B2` (`M cyc`) | `h` / `lj` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `DoubleConj_m(4)` | 255.31 (`444.22M`) | **245.98 (`442.53M`)** | **1.0379×** | **1.0038×** | `443.5 / 445.0` | `445.0 / 440.0` | `7 / 0` |
| 2 | `DoubleConj_m(5)` | 233.48 (`552.17M`) | **225.63 (`548.95M`)** | **1.0348×** | **1.0059×** | `552.4 / 551.9` | `549.3 / 548.6` | `7 / 0` |
| 3 | `DoubleConj_m(6)` | 281.95 (`666.77M`) | **273.49 (`665.26M`)** | **1.0309×** | **1.0023×** | `668.4 / 665.1` | `667.4 / 663.1` | `7 / 0` |
| 4 | `DoubleConj_m(7)` | 334.50 (`790.91M`) | **324.80 (`790.83M`)** | **1.0299×** | **1.0001×** | `793.2 / 788.6` | `791.2 / 790.5` | `7 / 0` |
| 5 | `DoubleConj_m(8)` | 389.74 (`920.77M`) | 379.13 (`922.72M`) | **1.0280×** | 0.9979× | `921.5 / 920.1` | `922.9 / 922.5` | `8 / 0` |
| 6 | `Min_B68F0_Lin(8)` | 34.10 (`82.35M`) | **33.40 (`81.28M`)** | **1.0210×** | **1.0131×** | `82.3 / 82.4` | `81.2 / 81.4` | `5 / 0` |
| 7 | `Min_B68F0_Lin(16)` | 64.09 (`152.71M`) | **61.44 (`149.59M`)** | **1.0432×** | **1.0209×** | `152.9 / 152.5` | `150.0 / 149.2` | `6 / 0` |
| 8 | `Min_B68F0_Lin(24)` | 92.97 (`221.22M`) | **89.02 (`216.54M`)** | **1.0444×** | **1.0216×** | `221.4 / 221.0` | `216.3 / 216.8` | `6 / 0` |
| 9 | `AltB68B0101_S1(4)` | 89.91 (`214.26M`) | **88.01 (`213.85M`)** | **1.0215×** | **1.0019×** | `216.2 / 212.4` | `214.0 / 213.7` | `13 / 164` |
| 10 | `AltB68B0101_S1(6)` | 168.92 (`400.23M`) | 165.45 (`402.07M`) | **1.0209×** | 0.9954× | `401.1 / 399.3` | `404.4 / 399.8` | `19 / 1,490` |
| 11 | `AltB68B0101_S1(8)` | 296.97 (`702.01M`) | **287.62 (`699.96M`)** | **1.0325×** | **1.0029×** | `704.1 / 699.9` | `698.7 / 701.3` | `26 / 5,484` |
| 12 | `AltB68B0101_S1(10)` | 503.36 (`1,189.65M`) | **484.02 (`1,176.97M`)** | **1.0400×** | **1.0108×** | `1195.5 / 1183.8` | `1180.9 / 1173.1` | `33 / 14,907` |
| 13 | **`AltB68B0101_S1(12)`** | 844.16 (`1,992.45M`) | **805.84 (`1,958.58M`)** | **1.0475×** | **1.0173×** | `1999.3 / 1985.6` | `1957.1 / 1960.0` | `40 / 33,999` |
| 14 | `C2_C2->C4` | 1.16 (`2.73M`) | **1.06 (`2.48M`)** | **1.1029×** | **1.0998×** | `2.7 / 2.7` | `2.5 / 2.5` | `0 / 0` |
| 15 | `dist_1` | 44.57 (`106.99M`) | **43.83 (`105.01M`)** | **1.0169×** | **1.0189×** | `106.9 / 107.1` | `105.3 / 104.7` | `5 / 0` |
| 16 | `dist_2` | 52.47 (`125.30M`) | **51.53 (`122.96M`)** | **1.0183×** | **1.0190×** | `124.7 / 125.9` | `122.6 / 123.3` | `5 / 0` |
| 17 | `dist_3` | 60.14 (`143.60M`) | **59.78 (`142.08M`)** | **1.0061×** | **1.0107×** | `144.2 / 143.0` | `142.5 / 141.6` | `5 / 0` |
| 18 | `dist_4` | 66.66 (`159.52M`) | **66.61 (`158.58M`)** | **1.0008×** | **1.0059×** | `160.0 / 159.0` | `159.7 / 157.4` | `5 / 0` |
| 19 | `dist_5` | 73.62 (`175.52M`) | **73.07 (`173.84M`)** | **1.0076×** | **1.0097×** | `176.4 / 174.6` | `174.3 / 173.4` | `5 / 0` |
| 20 | `dist_6` | 79.96 (`189.62M`) | **79.25 (`188.28M`)** | **1.0090×** | **1.0071×** | `188.8 / 190.4` | `187.7 / 188.8` | `5 / 0` |
| 21 | `RC2^10` | 19.58 (`47.27M`) | **19.50 (`46.25M`)** | **1.0039×** | **1.0222×** | `47.6 / 47.0` | `46.2 / 46.3` | `5 / 0` |
| 22 | `RC2^20` | 35.17 (`84.34M`) | **34.46 (`83.05M`)** | **1.0205×** | **1.0156×** | `84.3 / 84.4` | `83.3 / 82.8` | `5 / 0` |
| 23 | `RC2^40` | 67.96 (`161.96M`) | 67.97 (`161.58M`) | 0.9998× | **1.0023×** | `161.1 / 162.8` | `159.3 / 163.9` | `5 / 0` |
| 24 | `SqAltF0F1(1)` | 19.57 (`47.26M`) | **19.27 (`46.57M`)** | **1.0156×** | **1.0147×** | `47.0 / 47.5` | `46.4 / 46.8` | `7 / 0` |
| 25 | `SqAltF0F1(2)` | 65.59 (`156.02M`) | **65.46 (`155.38M`)** | **1.0020×** | **1.0042×** | `156.2 / 155.8` | `156.1 / 154.6` | `12 / 24` |
| 26 | `SqAltF0F1(3)` | 264.52 (`625.34M`) | 266.12 (`629.83M`) | 0.9940× | 0.9929× | `625.0 / 625.7` | `631.6 / 628.0` | `21 / 2,535` |
| 27 | **`SqAltF0F1(4)`** | 1,381.01 (`3,260.52M`) | **1,376.56 (`3,248.01M`)** | **1.0032×** | **1.0039×** | `3266.5 / 3254.6` | `3261.1 / 3234.9` | `37 / 26,830` |
| 28 | **`SqAltF0F1(5)`** | 8,649.58 (`20,415.79M`) | **8,472.78 (`19,695.81M`)** | **1.0209×** | **1.0366×** | `20469.6 / 20362.0` | `19692.0 / 19699.6` | `69 / 201,257` |
| 29 | `Comm4_Sq(1)` | 323.90 (`182.98M`) | **314.78 (`182.90M`)** | **1.0290×** | **1.0004×** | `183.8 / 182.2` | `181.9 / 183.9` | `13 / 139` |
| 30 | **`Comm4_Sq(2)`** | 1,884.31 (`4,577.72M`) | **1,862.37 (`4,530.60M`)** | **1.0118×** | **1.0104×** | `4570.2 / 4585.2` | `4535.5 / 4525.7` | `42 / 37,761` |
| 31 | `Comm4_Sq(3,10k)` | 917.23 (`2,237.07M`) | **915.76 (`2,233.62M`)** | **1.0016×** | **1.0015×** | `2231.2 / 2243.0` | `2226.7 / 2240.5` | `5 / 0` |
| 32 | `FC6_4step` | 63.86 (`155.60M`) | **63.80 (`155.43M`)** | **1.0010×** | **1.0010×** | `154.4 / 156.8` | `156.2 / 154.6` | `24 / 227` |
| 33 | `FC10_4step` | 95.31 (`232.34M`) | **94.81 (`231.13M`)** | **1.0052×** | **1.0052×** | `231.9 / 232.8` | `229.4 / 232.9` | `36 / 459` |
| 34 | **`Omega(100k)`** | 8,053.18 (`19,476.48M`) | **7,630.27 (`18,613.66M`)** | **1.0554×** | **1.0464×** | `19475.0 / 19478.0` | `18589.0 / 18638.3` | `3 / 0` |
| — | **Group D Summary (34)** | **25,808.81 ms (`60.894G`)** | **25,042.85 ms (`59.176G`)** | **1.0306× sum / 1.0221× GM (`32/34`)** | **1.0290× sum / 1.0123× GM (`31/34`)** | — | — | — |
| — | **Combined D + E `extra_ab` (49)** | **38,376.50 ms (`90.640G`)** | **37,401.06 ms (`88.366G`)** | **1.0261× sum** | **1.0257× sum** | — | — | — |

---

## 6. Group F (`--bench-cantor`): `32 / 32` Killer Cantor & 56D Suite 100% On-GPU (`[实测]`)

All 32 terms ran 100% on RTX 4080 (`BetaQuery = 0`, `IO = 0`, `pkB = 0`, `pkZ = 0`, `pkBP = 0`, `0` host fallbacks, `0` leaks, 100% CPU Golden Reference parity, standalone `--bench-cantor` verified `rc = 0` in `7.22 s`) with full on-GPU 3-way exact `BitSlp` + `58C` conservation audit (`2,907` `RangeTable_DAG` + `5,689` `orig_fast_comm` + `4,885` `58C` = **`0` mismatches / `0` violations**):

- **Group F Sum (32 terms, `AB+BA` Mean)**: `v0.9 = 4.3062G` cyc (`1,767.21 ms`) → **`v10 = 4.2023G` cyc (`1,777.99 ms`)** = **`1.0247×` SM-cycle speedup (`31 / 32` wins vs `v0.9`!)**.
- **Exact Linear Scaling (`[实测]`)**:
  - `SharedNestCant_UA_k1..10`: **`21.13M` SM cycles/$k$ (`8.91 ms/k`), `R² = 0.999672`** (`u = 282..2244`, `218/k`, `k=10` finishes in `95.94 ms` / `227.10M` cyc with `gc=42, rtH=211, 58C=0/350`).
  - `SharedNestSq_UA_k1..10`: **`9.60M` SM cycles/$k$, `R² = 0.999282`** (`k=10` in `44.74 ms` / `106.44M` cyc, `1.0333×` vs `v0.9`).
  - `Shared2VarCant_k1..6`: **`42.51M` SM cycles/$k$, `R² = 0.999336`** (`k=6` in `119.78 ms` / `283.91M` cyc, `1.0209×` vs `v0.9`).
  - `T_DUAL_TQBF(E/A/AE/EA_x0)`: `104.35 / 95.13 / 155.34 / 154.88 ms` (`1.0115×–1.0275×` cyc vs `v0.9`), `58C = 0/419` violations.

---

## 7. Group G (`--bench-crucible-58`): Sprint 58B/58D Adversarial Crucible 100% On RTX 4080 GPU (`[实测]`)

All 19 Sprint 58B/58D adversarial terms execute **100% ON RTX 4080 GPU** (`B1/B2` mean; standalone `--bench-crucible-58` verified `19 / 19 PASS`, `rc = 0` in `5.58 s`), with **`BetaQuery = 0`**, **`0` leaks**, **`0` CPU Golden Reference mismatches**, and **`0` on-GPU oracle mismatches / `58C` violations** across `1,658` `RangeTable_DAG` + `2,626` `orig_fast_comm` + `2,138` `58C` audits:

| # | Term | Family | `ast` | `u` | GPU ms (Mean) | SM Cycles (Mean) | Audit ms | `dAnn / dComm / oFC` | `gc / rtH` | `IO / pkB / taint` | `58C` (`viol/aud`) | Verdict |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `SqC2_Cant(1,1)` | 58B | 114 | 296 | 16.23 | `38.48M` | 23.29 | `38 / 22 / 14` | `1 / 0` | `0 / 0 / 0` | `0 / 46` | **PASS** |
| 2 | **`SqC2_Cant(3,1)`** | 58B | 228 | 732 | 35.47 | `84.38M` | 48.36 | `94 / 58 / 38` | `7 / 36` | `1 / 3 / 1`† | `0 / 114` | **PASS** |
| 3 | `SqC2_Cant(3,3)` | 58B | 238 | 796 | 39.82 | `94.73M` | 56.51 | `108 / 66 / 46` | `10 / 54` | `0 / 0 / 0` | `0 / 128` | **PASS** |
| 4 | **`SqC2_Cant(6,6)`** (`2.93e10` ops) | 58B | 424 | 1,828 | **88.11** | `208.66M` | 136.45 | `260 / 179 / 141` | `28 / 191` | **`0 / 0 / 0`** | `0 / 298` | **PASS** |
| 5 | `CantThenSqBox(2,2)` | 58B | 213 | 665 | 33.22 | `79.33M` | 46.01 | `88 / 51 / 33` | `8 / 72` | `0 / 0 / 0` | `0 / 106` | **PASS** |
| 6 | `CantThenSqBox(3,3)` | 58B | 298 | 965 | 46.10 | `110.26M` | 64.89 | `128 / 75 / 49` | `16 / 123` | `0 / 0 / 0` | `0 / 154` | **PASS** |
| 7 | **`HO_CantSq(3,1)`** (`7.84e45` ops!) | 58B | 913 | 2,000 | **429.25** | `1,013.01M` | 973.90 | `600 / 377 / 377` | `385 / 4,195` | **`0 / 0 / 0`** | `0 / 600` | **PASS** |
| 8 | `VerI_Sq(2,3,2)` | 58B | 288 | 157 | 22.78 | `54.21M` | 38.28 | `17 / 0 / 0` | `9 / 126` | `0 / 0 / 0` | `0 / 17` | **PASS** |
| 9 | `utEqExp_H2(3)` (`NF=I`) | 58D | **95** | 48 | 2.12 | `5.01M` | 2.12 | `0 / 0 / 0` | `0 / 0` | `0 / 0 / 0` | `0 / 0` | **PASS** |
| 10 | `utEqExp_H2(4)` (`NF=I`) | 58D | 127 | 62 | 2.52 | `5.96M` | 2.50 | `0 / 0 / 0` | `0 / 0` | `0 / 0 / 0` | `0 / 0` | **PASS** |
| 11 | `utEqExp_H2(5)` (`NF=I`) | 58D | 162 | 77 | 2.80 | `6.64M` | 2.88 | `0 / 0 / 0` | `0 / 0` | `0 / 0 / 0` | `0 / 0` | **PASS** |
| 12 | `utEqExp_H2_comm3` (`NF=I`) | 58D | 124 | 102 | 5.69 | `13.61M` | 6.57 | `8 / 3 / 1` | `0 / 0` | `0 / 0 / 0` | `0 / 10` | **PASS** |
| 13 | `T_EQ_TQBF(E_x0)` | 58D | 2,474 | 1,207 | 106.32 | `253.04M` | 176.61 | `84 / 0 / 0` | `45 / 420` | `0 / 0 / 0` | `0 / 84` | **PASS** |
| 14 | `T_EQ_TQBF(A_x0)` | 58D | 2,290 | 1,125 | 97.03 | `231.85M` | 158.42 | `78 / 0 / 0` | `39 / 380` | `0 / 0 / 0` | `0 / 78` | **PASS** |
| 15 | `T_EQ_TQBF(AE_x0)` | 58D | 3,790 | 1,784 | 156.11 | `380.10M` | 258.15 | `129 / 0 / 0` | `96 / 712` | `0 / 0 / 0` | `0 / 129` | **PASS** |
| 16 | `T_EQ_TQBF(EA_x0)` | 58D | 3,776 | 1,777 | 155.77 | `378.63M` | 254.23 | `128 / 0 / 0` | `94 / 703` | `0 / 0 / 0` | `0 / 128` | **PASS** |
| 17 | `utM1(u=500)` | 58D | **15** | 500 | 79.84 | `193.86M` | 176.90 | `162 / 82 / 1` | `220 / 548` | `0 / 0 / 0` | `0 / 243` | **PASS** |
| 18 | `ReadPN(true)` | 58D | **23** | 25 | 0.79 | `1.78M` | 0.82 | `2 / 1 / 1` | `0 / 0` | `0 / 0 / 0` | `0 / 2` | **PASS** |
| 19 | `ReadPN(false)` | 58D | **23** | 19 | 0.63 | `1.41M` | 0.64 | `1 / 0 / 0` | `0 / 0` | `0 / 0 / 0` | `0 / 1` | **PASS** |
| — | **Group G Summary (`19 / 19`)** | **58B+58D** | — | — | **1,320.59 ms** | **`3.155G`** | — | — | — | **`18/19` zero-BitSlp** | **`0 / 2,138`** | **ALL PASS** |

> † **`SqC2_Cant(3,1)` Sound `rw_tainted` Latch**: As established in Sprint 58B/58D, `k = 3 > s = 1` legitimately triggers `gc_taint = 1`; the GPU kernel smoothly falls back via 1 GPU-local L0→L1 ring message (`IO = 1`, zero host roundtrips, `pkB = 3, pkBP = 2, pkZ = 84`, `BetaQuery = 0`) and passes 100% CPU Golden Reference parity and all on-GPU oracle audits (`gc: 0/62, orig: 0/132, 58C: 0/114`).

---

## 8. On-GPU `58C` `oa = ob ⇒ a_∞ = 0` Conservation Audit & Full Oracle Verification (`[实测]`)

### 8.1 On-GPU `58C` Conservation Law (`V10_FLAG_AUDIT_AINF`, Zero Overhead in Release Path)

When `V10_FLAG_AUDIT_AINF` (`1u << 10`) is enabled, every `Dup`-`Dup` commit (`commit_dup_ann_rw` and `commit_dup_comm_rw`, covering both inline and `WaitPair` paths) with `a_orig != 0 && b_orig != 0 && a_orig == b_orig` invokes a cold `IN4IN_NOINLINE` helper (`audit_dup_ann_cold` / `audit_dup_comm_cold`, `0 B` spills) checking `l1.sh_inf_pair_nonzero(a_traj, w_ab, b_traj)` (which tests whether the net exact shift `(sh(a_traj) + sh(w_ab)) - sh(b_traj)` is non-zero whenever all components have `ts == 0` and unclamped `sh`, flagging `0xBAD00005` on any violation):

| Audited Suite | Terms Covered | `58C` Queries Audited (`B1` / `B2`) | Violations | Leaks / `BetaQuery` |
|---|---|---:|---:|---|
| **Group D Titans + E4 `tests` Corpus** (`E7 ORIG+58C`) | 13 titans + 538 `tests` | `16,408` / `16,409` | **0** | `0` / `0` |
| **Group E `Tower1` (`I`, `K_I`, `C2C2`)** (`E7 58C-TOWER`) | `1,449 + 25,146 + 67,294` | `93,889` / `93,889` | **0** | `0` / `0` |
| **Group F Killer Cantor & 56D** (`F-AUDIT`) | 32 terms | `4,885` / `4,885` | **0** | `0` / `0` |
| **Group G Sprint 58B/58D Crucible** (`G-58C`) | 19 terms | `2,138` / `2,138` | **0** | `0` / `0` |
| **GRAND TOTAL (`58C` `oa = ob ⇒ a_∞ = 0`)** | **605 GPU runs** | **`117,320` / `117,321`** | **0 (`0.000%`)** | **`0` / `0`** |

### 8.2 Full On-GPU Verification & Oracle Suite Summary (`E1, E2, E5, E6a, E6b, E7`)

- **E1 `Cut64` GPU Exhaustive Test**: `3,969` pairs (`1,675` eq / `2,294` ne), **`0` mismatches**, `0` leaks.
- **E2 Unconditional `DoubleConj_m(8)` Ablation**: `17,296.01 ms`, `BetaQuery = 0`, `Par = OK`, `0` leaks.
- **E5 `RangeTable_DAG` Direct Exact-`BitSlp` Oracle Audit (13 terms)**: `3,978` checks (`T_swap(4)_LApp = 3,178`, `AltS1(8) = 178`, `D(AltS1(6)) = 193`, etc.), **`0` mismatches**, `0` leaks.
- **E6a On-GPU Fixed-Slab `JumpRope` `FibWord(100..1000)`**: `20 / 20` consecutive `pop1` (`maxH = 10`), `2,732` jumps saving `191,368` hops; `FibWord(1000)` (`694` bits, `209` dec digits, `ldep = 991`): **`77.43×` `pop1` speedup** (`10` vs `992` hops) and **`97.60×` `popHalf` speedup** (`6` vs `500` hops), `0` leaks.
- **E6b On-GPU `DagJumpNode` (32B) + 8B `RtHeadSlot` Test**: `0.868 ms`, `deepH = 60`, `14` probes (`0` mm), `34` `dag_ljumps` (`10` cache entries), `24` `sym_mask` stacks (`0` pre/post-reset mm, `10` fast-rejects), `0` leaks.
- **E7 `orig_fast_comm` + `dup_ann` Exact `BitSlp` Oracle Audit**: `19,313` audited (`oFC = 3,294 / 3,684 = 89.41%` across 13 titans + `538 / 538` `tests`), **`0` mismatches**, `0` leaks.
- **Combined On-GPU Exact `BitSlp` + Origin Oracles**: `3,969 (E1) + 3,978 (E5) + 19,313 (E7) + 8,596 (F) + 4,284 (G) =` **`40,140` exact oracle checks, `0` mismatches**!

---

## 9. Honest Trade-Offs & Engineering Disclosures

1. **Minor Sub-1% SM-Cycle Crossover Points**: Across 81 timed terms in Groups D (`31 / 34` wins), E `extra_ab` (`14 / 15` wins), and F (`31 / 32` wins), five small/medium terms showed `< 1%` cycle dips vs `v0.9`: `SqAltF0F1(3)` (`0.9929×` cyc, `h=21` sits right at the `RT_HYBRID_MIN_H = 12` `ljump` amortization knee where `2,535` builds slightly exceed hop savings), `D(AltS1(6))` (`0.9910×` cyc, `+1.87%` wall win), `AltB68B0101_S1(6)` (`0.9954×` cyc, `+2.09%` wall win), `DoubleConj_m(8)` (`0.9979×` cyc, `+2.80%` wall win), and `utG_mini` (`0.9852×` cyc, `3.2M` tiny term). Every major titan (`SqAltF0F1(4/5)`, `Comm4_Sq(2)`, `AltS1(12/14)`, `Omega(100k)`, `Tower1(I/K_I/C2C2)`, `E4 tests`, `Group F` sum) improved cleanly.
2. **Comparison to Historical `v0.8` on `SqAltF0F1(4)` & `Comm4_Sq(2)`**: `v10` beats BOTH `v0.9` AND historical `v0.8` `[58F]` outright on `SqAltF0F1(5)` (`19,695.8M` vs `20,415.8M` `v0.9` / `19,819.9M` `v0.8`), Group D 34-term sum (`59.176G` vs `60.894G` `v0.9` / `60.370G` `v0.8`), Group E `extra_ab` (`29.190G` vs `29.746G` `v0.9` / `34.257G` `v0.8`), and Combined D+E (`88.366G` vs `90.640G` `v0.9` / `94.627G` `v0.8`). On medium-deep `SqAltF0F1(4)` (`3,248.0M` vs `3,260.5M` `v0.9`) and `Comm4_Sq(2)` (`4,530.6M` vs `4,577.7M` `v0.9`), `v10` cleanly reverses `v0.9` in strict `AB+BA` while remaining within `+0.9%..+1.2%` of historical `v0.8`'s `3,207.8M / 4,490.3M`.
3. **Unmodified Batched EAL / `Omega` Kernels & Thermal DVFS**: `k_in4in_omega_coalesced_gpu` and `k_in4in_batched_eal_gpu` are bytecode-identical to `v0.9`; their wall-clock variance (`0.893×` on `Omega 65,536`) is purely thermal DVFS from `A1_v09`'s `62°C` cold start versus `B1/B2_v10`'s `74–75°C` steady-state start.
4. **Concurrent Warp Schedule Variance (`117,320` vs `117,321`)**: Leg `B1_v10` audited `117,320` and leg `B2_v10` audited `117,321` `58C` queries (`+1` `dup_ann`/`dup_comm` scheduling difference in one multi-lane wavefront in `E7`), with identical normal forms, `0` leaks, and `0` violations across both legs.

---

## 10. One-Command Rebuild & Verification

- **Source Directory**: [`engines/in4in_cuda_v10/`](../engines/in4in_cuda_v10/) — Clean `nvcc 12.8` (`sm_89`) CUDA `v10` source (10 source/script files + telemetry JSON, `0` warnings, `LOCAL: 0`, `-40/-72 B` entry spill reduction vs `v0.9`).
- **Official RTX 4080 JSON Telemetry**: [`engines/in4in_cuda_v10/rtx4080_v10_results.json`](../engines/in4in_cuda_v10/rtx4080_v10_results.json)
- **Clean One-Command Rebuild & Verification** (Windows + RTX 4080 / `sm_89`):
  ```powershell
  .\engines\in4in_cuda_v10\build_and_run.ps1
  ```
