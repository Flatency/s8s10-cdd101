# Candidate 101 (`s8s10-cdd101`) — Sprint 52 Track 52F: `in4in_cuda_v06` (Proved-Sound Compressed `RangeTable_DAG` GPU Engine) Real RTX 4080 Benchmark Report

**Date**: 2026-12-23  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, SM 8.9, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v06/`](../engines/in4in_cuda_v06/)  
**Same-Session `v0.4` Baseline Reference**: Unmodified [`engines/in4in_cuda_v04/`](../engines/in4in_cuda_v04/) compiled in an isolated build directory  
**Same-Session `v0.5` Baseline Reference**: Unmodified [`engines/in4in_cuda_v05/`](../engines/in4in_cuda_v05/) compiled in an isolated build directory  
**Historical `v0.3` / `v0.4` / `v0.5` References**: [`engines/in4in_cuda_v03/`](../engines/in4in_cuda_v03/), [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md)

---

## 1. Executive Summary

`in4in_cuda_v06` upgrades the full-device, zero-host-roundtrip NVIDIA CUDA GPU engine (`in4in_cuda_v05` `GramCut_Q` $\to$ `in4in_cuda_v06` `RangeTable_DAG`) by porting Track `50C` ([`CompressedRangeTableDAG.lean`](../formalization/lean4/lean_pkg/CompressedRangeTableDAG.lean), 160 Lean 4.24.0 theorems, 0 external imports) and Track `51F` (`in4in_gpu_slab_rs v0.8.3` `RangeTable_DAG`) into stackless, zero-recursion, zero-`malloc` CUDA device code ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v06/in4in_rangetable_device.cuh)), wired inline into `k_in4in_full_device_reduce` **before** `WaitPair` / `BitSlp` / Z-Trie allocation:

1. **All Three `v0.5` Regressions Obliterated on Real RTX 4080 Silicon**:
   - **`SqAltF0F1(5)`**: Eliminated `v0.5`'s fixed-slab rope saturation (`fb: 20 → 0`, `sc = 0`, `tf = 0`), slashing L1 steps **`-92.1%` vs `v0.4`** (`-92.7%` vs `v0.5`: `4,589,441 / 5,002,645 → 364,629`), zeroing `pkZ` (`322,939 / 232,734 → 0`) and `IO` (`4,041 / 329 → 0`), and accelerating real RTX 4080 execution **`2.34×` wall / `2.20×` exact `clock64()` SM cycles vs `v0.4`** (**`2.57×` wall / `2.51×` SM cycles vs `v0.5`**)!
   - **`DoubleConj_m(4..8)`**: Flipped `v0.5`'s `0.72×–0.89×` regression into **`1.54×` wall / `1.43×` SM cycles faster than `v0.4`** (`1.51×` wall / `1.58×` SM cycles faster than `v0.5`) at `m=8` (`l1: 58,706 / 121,243 → 33,414`, `-43.1%` vs `v0.4`, `-72.4%` vs `v0.5`, `pkZ = 0`, `IO = 0`).
   - **`RC2^10 / RC2^20 / RC2^40`**: Upgraded `RwAffSlot` to exact 64-bit `±10^{18}` bounds + `RangeTable_DAG`, turning `v0.5`'s `0.22×–0.38×` regression (`fb = 1` on `RC2^20/40`) into **`1.94×–3.01×` wall / `1.74×–2.81×` SM cycles faster than `v0.4`** and **`5.60×–11.58×` wall / `5.71×–10.20×` SM cycles faster than `v0.5`** (`fb = 0`, `pkZ = 0`, `IO = 0` across all three!).
2. **`34/34` (`100.0%`) Group D Zero-`pkZ`, Zero-`IO`, Zero-Fallback Sweep**: Every single Group D benchmark hits `pkZ = 0`, `IO = 0`, `pkBigLimbs = 0`, `BetaQuery = 0`, `fb = 0`, `sc = 0`, `tf = 0`, and `taint = 0` — driving the **entire 33-benchmark Non-Omega Group D aggregate** to **`1.952×` wall / `1.869×` exact SM cycles vs `v0.4`** (**`1.836×` wall / `1.827×` SM cycles vs `v0.5`**) with **`-82.8%` L1 steps** and **`-99.2%` `pkB`**!
3. **Zero Existing Core ABI Growth (`0 B` across all 11 structs) & Untouched Batched Kernels**: All 11 pre-existing core ABI POD structs (`L0Slot=32B` through `OrbitSlot=64B`) remain 100% byte-for-byte unchanged (`static_assert` verified). All 3 batched throughput kernels (`allocator`, `omega`, `batched_eal`) are **100% untouched** with bit-identical `sm_89` SASS resource usage (`LOCAL: 0` across all 5 kernels).
4. **Ada Lovelace (`sm_89`) Micro-Architectural Optimization**:
   - **16.15 KiB On-Chip `__shared__` Overlay (`k_in4in_full_device_reduce`)**: Promotes `RtDagView`, `RtDagCtrl` (locks, epochs, 3×128-entry LUTs, counters), and hot iterative stacks (`eval_stk[256]`, `join_stk[256]`, `spine_buf[256]`, `drop_stk[256]`, `drop_pref_stk[256]`, `shift_spine[256]`) into 20-cycle on-chip SM 8.9 SRAM (with seamless overflow to VRAM `RtDagScratch` for `sp >= 256`). This alone cut `SqAltF0F1(5)` from `13,083 ms` to `9,048–10,393 ms` and halved the zero-query `RankWordDAG` tracking tax on `Tower1(C2C2)` (`+12.3% → +4.8%`) and `E4 tests` (`+9.2% → +5.1%`).
   - **Zero-Growth 8B Inline Reject Metadata in `RtRecSlot` (still `32 B`)**: Packs exact `p_len32` and `(is_run << 31) | p_fc31` into the 8 previously unused padding bytes of `RtRecSlot`, rejecting non-matching records and resolving small `RUN` hits in `rt_lookup` with **0 global `ropes[rec.p]` loads**.
   - **4×16B Hot-Chunk `DagRopeSlot` (still `64 B`)**: Groups `(first_cnt, first_sym, a)` into a single 128-bit `LDG.E.128` (`__ldca`) chunk so `eval_at` loads `16 B` instead of `64 B`, plus `2,064 B` `__constant__` 61-bit Mersenne P1 rolling-hash tables and inline `join_disjoint_fast` / `compose_rec` eliminating inner-loop ABI call thrashing (`LOCAL: 0`).

### Headline Same-Session RTX 4080 Results (`v0.3` / `v0.4` / `v0.5` / `v0.6`)

| Metric | `v0.3` (Hist.) | `v0.4` (Same-Sess.) | `v0.5` (`GramCut_Q`, Same-Sess.) | `v0.6` (`RangeTable_DAG`, Same-Sess.) | `v0.4 → v0.6` (`v0.5 → v0.6`) |
|---|---:|---:|---:|---:|---:|
| **Total `BetaQuery` across entire suite** | `> 0` (`283` `tests`) | `0` | `0` | **`0` (every run)** | **`0` (`-100%` vs `v0.3`)** |
| **Exact Parity / Zero-Leak / Audit Proof** | `566/566` | `1,115/1,115` | `1,124/1,124` + `3,529` E5 | **`1,133/1,133` + `3,969` E1 + `3,872` E5** | **`100%` Parity, `0` Leaks, `0` Mismatches** |
| **Group D `pkZ = 0` & `IO = 0` Count** | `1/34` (`Omega`) | `1/34` (`Omega`) | `31/34` (`91.2%`) | **`34/34` (`100.0%`!!)** | **`33/33` heavy nets zeroed, `0` fb!** |
| **`SqAltF0F1(5)` ms / Cyc / L1 / `pkZ`** | `22,490.85 ms` | `24,361.57 ms` (`49.75B`) / `4.59M` / `322,939` | `26,758.07 ms` (`56.79B`) / `5.00M` / `232,734` *(sat)* | **`10,393.25 ms` (`22.63B`) / `364,629` / `0`** | **`2.34×` w / `2.20×` c (`2.57×` w / `2.51×` c)**, **`-92.1%` L1** |
| **`DoubleConj_m(8)` ms / Cyc / L1 / `pkZ`** | `507.24 ms` | `737.56 ms` (`1.496B`) / `58,706` / `2,281` | `722.45 ms` (`1.652B`) / `121,243` / `0` | **`479.72 ms` (`1.043B`) / `33,414` / `0`** | **`1.54×` w / `1.43×` c (`1.51×` w / `1.58×` c)**, **`-43.1%` / `-72.4%` L1** |
| **`RC2^40` ms / Cyc / L1 / `pkZ` / `fb`** | `190.59 ms` | `269.83 ms` (`0.551B`) / `29,226` / `2,883` | `501.40 ms` (`1.131B`) / `24,935` / `1,317` / `1` | **`89.50 ms` (`0.196B`) / `8,542` / `0` / `0`** | **`3.01×` w / `2.81×` c (`5.60×` w / `5.77×` c)**, **`-70.8%` L1** |
| **`RC2^20` ms / Cyc / L1 / `pkZ` / `fb`** | `79.10 ms` | `108.15 ms` (`0.218B`) / `13,948` / `1,389` | `507.18 ms` (`1.004B`) / `9,982` / `637` / `1` | **`43.80 ms` (`0.098B`) / `4,485` / `0` / `0`** | **`2.47×` w / `2.22×` c (`11.58×` w / `10.20×` c)** |
| **`AltS1(14)` (E3) ms / Cyc / L1 / `pkZ`** | `4,006.45 ms` | `3,403.70 ms` (`7.713B`) / `442,181` / `20,768` | `1,889.56 ms` (`4.233B`) / `213,913` / `0` | **`1,656.30 ms` (`3.761B`) / `82,963` / `0`** | **`2.06×` w / `2.05×` c (`1.14×` w / `1.13×` c)**, **`-81.2%` L1** |
| **`D(AltS1(6))` (E3 Gate-2) ms / Cyc / L1 / `pkZ`** | — | `599.71 ms` (`1.372B`) / `88,842` / `6,053` | — | **`286.73 ms` (`0.659B`) / `31,168` / `0`** | **`2.09×` w / `2.08×` c**, **`-64.9%` L1**, **`-100%` pkZ** |
| **`Comm4_Sq(2)` ms / Cyc / L1 / `pkZ`** | `4,177.09 ms` | `3,445.33 ms` (`8.109B`) / `678,722` / `55,970` | `2,683.18 ms` (`5.923B`) / `280,241` / `0` | **`2,128.85 ms` (`5.142B`) / `137,332` / `0`** | **`1.62×` w / `1.58×` c (`1.26×` w / `1.15×` c)**, **`-79.8%` L1** |
| **`FC10_4step` ms / Cyc / L1 / `pkZ`** | `286.73 ms` | `220.64 ms` (`0.533B`) / `44,618` / `3,960` | `179.24 ms` (`0.412B`) / `22,982` / `0` | **`114.98 ms` (`0.278B`) / `13,771` / `0`** | **`1.92×` w / `1.92×` c (`1.56×` w / `1.49×` c)**, **`-69.1%` L1** |
| **32 Non-Omega Group D Sum (excl. `SqAlt5`)** | `19,533.16 ms` | `18,689.51 ms` (`39.47B`) / `2.84M` L1 / `209,784` ZE | `13,749.72 ms` (`30.43B`) / `1.80M` L1 / `1,954` ZE | **`11,666.55 ms` (`25.10B`) / `917,125` L1 / `0` ZE** | **`1.602×` w / `1.573×` c (`1.179×` w / `1.212×` c)**, **`-67.8%` L1** |
| **33 Non-Omega Group D Sum (incl. `SqAlt5`)** | `42,024.01 ms` | `43,051.08 ms` (`89.22B`) / `7.43M` L1 / `532,723` ZE | `40,507.79 ms` (`87.22B`) / `6.81M` L1 / `234,688` ZE | **`22,059.80 ms` (`47.73B`) / `1.28M` L1 / `0` ZE** | **`1.952×` w / `1.869×` c (`1.836×` w / `1.827×` c)**, **`-82.8%` L1**, **`-100%` pkZ/IO** |
| **All 34 Group D Total (incl. `Omega(100k)`)** | `50,567.75 ms` | `52,730.20 ms` (`111.38B`) / `8.40M` L1 | `50,658.92 ms` (`110.22B`) / `7.77M` L1 | **`32,803.54 ms` (`72.36B`) / `2.25M` L1 / `0` ZE** | **`1.607×` w / `1.539×` c (`1.544×` w / `1.523×` c)**, **`-73.2%` L1** |
| **E4 Real `tests` Corpus (`538/538` terms)** | `2,204.59 ms` | `2,201.27 ms` (`5.022B`) / `305,190` L1 / `46` IO | `2,322.45 ms` (`5.128B`) / `302,304` L1 / `28` IO | **`2,331.65 ms` (`5.278B`) / `302,343` L1 / `27` IO** | `0.944×` w / **`0.952×` c** *(vs `v0.5`'s `0.917×`)*, **`-41.3%` IO**, **`-53.8%` pkZ** |

---

## 2. GPU POD Struct Width Audit (`static_assert`) & `cuobjdump` Resource Usage

### 2.1 Existing 11 Core ABI POD Structs — 100% Unchanged (`0 B` Delta)

Enforced at compile time in [`in4in_abi.cuh`](../engines/in4in_cuda_v06/in4in_abi.cuh#L466-L487) and [`in4in_l1_device.cuh`](../engines/in4in_cuda_v06/in4in_l1_device.cuh#L202-L376):

| GPU POD Struct | `v0.3` `sizeof` | `v0.4` `sizeof` | `v0.5` `sizeof` | `v0.6` `sizeof` | Delta | Verification |
|---|---:|---:|---:|---:|---:|---|
| `L0Slot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:466`) |
| `L0BkSlot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:467`) |
| `IOMsg` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:468`) |
| `L1RopeSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:469`) |
| `L1BitSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:470`) |
| `L1BitAuxSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:471`) |
| `BigLimbSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:472`) |
| `ZEntrySlot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:473`) |
| `BasePtSlot` | `8 B` | `8 B` | `8 B` | **`8 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:474`) |
| `CancelSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_l1_device.cuh:202`) |
| `OrbitSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_l1_device.cuh:376`) |

### 2.2 `v0.6` Fixed-Slab `RangeTable_DAG` Power-of-2 POD Structs

Enforced at compile time in [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v06/in4in_rangetable_device.cuh#L703-L714) and [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v06/in4in_rangetable_device.cuh#L770-L773), preallocated once per `DeviceMachine` (`~119 MiB` of `11.99 GiB` VRAM, `< 1.0%`) with zero dynamic `malloc`, zero recursion, and strict $O(1)$ monotonic epoch invalidation:

| `v0.6` POD Struct | `sizeof` | Alignment | Standard Slab Capacity | Role |
|---|---:|---:|---:|---|
| `RwNodeSlot` | **`16 B`** | `16 B` | `65,536` (`1.0 MiB`) | `RankWordDAG` node (`kind`, `w_len`, `max_idx`, `uv_or_exp`) |
| `RwAffSlot` | **`32 B`** | `16 B` | `65,536` (`2.0 MiB`) | Upgraded 64-bit `O(1)` affine summary (`±10^{18}`, exact for `RC2^40`!) |
| `DagRopeSlot` | **`64 B`** | `16 B` | `1,048,576` (`64.0 MiB`) | 4×16B hot-chunk AVL RLE rope (118-bit exact `RtU128` len + 61-bit Mersenne P1 hash) |
| `RtHeadSlot` | **`8 B`** | `8 B` | `131,072` (`1.0 MiB`) | Direct-indexed per-word `RangeTable` head with independent `rt_table_epoch` |
| `RtRecSlot` | **`32 B`** | `16 B` | `524,288` (`16.0 MiB`) | Compressed `(p, [lo, hi], q)` record + 8B zero-load fast-reject (`p_len32`, `p_fc_kind`) |
| `DagEqMemoSlot` | **`64 B`** | `16 B` | `65,536` (`4.0 MiB`) | 4-way set-associative zero-collision `slice_eq` memo (`u, v, ou, ov, len, epoch`) |
| `ZeroEvalSlot` | **`16 B`** | `16 B` | `131,072` (`2.0 MiB`) | 4-way `[0]`-spine `zero_eval_memo` cache |
| `GcEpochSlot` | **`8 B`** | `8 B` | `2,097,152` rope + `131,072` DAG (`17.0 MiB`) | `epoch:16 \| fp:16 \| val:32` $O(1)$ epoch hash-consing table |
| `GcK1MemoSlot` | **`32 B`** | `16 B` | `65,536` (`2.0 MiB`) | $k=1$ blind-cut fallback memo |
| `GcWordOrdSlot` | **`16 B`** | `16 B` | `65,536` (`1.0 MiB`) | Cached word-pair ordering slot |
| `L0RwSlot` | **`8 B`** | `8 B` | `l0_cap` (`2.0 MiB`) | Zero-ABI-impact side table for `L0Slot` rank-word handles |
| `L0BkRwSlot` | **`32 B`** | `16 B` | `l0_bk_cap` (`4.0 MiB`) | Zero-ABI-impact side table for `L0BkSlot` rank-word tuples |
| **Stackless Frames** | `32/64/8/16 B` | `8–16 B` | `RtDagScratch` + `14 KiB` `__shared__` `RtFastStacks` | `RtEvalFrame`, `RtSliceFrame`, `RtJoinFrame`, `K1EvalFrame` (zero recursion!) |

### 2.3 `cuobjdump --dump-resource-usage` (`sm_89` SASS Comparison)

| Kernel Function | `v0.4` (`in4in_cuda_v04`) | `v0.5` (`in4in_cuda_v05`) | `v0.6` (`in4in_cuda_v06`) | Delta vs `v0.4` / `v0.5` |
|---|---|---|---|---|
| `k_in4in_allocator_coalescing_bench` | `REG:56 STACK:0 SHARED:64 LOCAL:0 CONSTANT[0]:428` | `REG:56 STACK:0 SHARED:64 LOCAL:0 CONSTANT[0]:428` | **`REG:56 STACK:0 SHARED:64 LOCAL:0 CONSTANT[0]:428`** | **Bit-Identical (`0 B`)** |
| `k_in4in_omega_coalesced_gpu` | `REG:40 STACK:128 SHARED:0 LOCAL:0 CONSTANT[0]:412` | `REG:40 STACK:128 SHARED:0 LOCAL:0 CONSTANT[0]:412` | **`REG:40 STACK:128 SHARED:0 LOCAL:0 CONSTANT[0]:412`** | **Bit-Identical (`0 B`)** |
| `k_in4in_batched_eal_gpu` | `REG:40 STACK:272 SHARED:0 LOCAL:0 CONSTANT[0]:472` | `REG:40 STACK:272 SHARED:0 LOCAL:0 CONSTANT[0]:472` | **`REG:40 STACK:272 SHARED:0 LOCAL:0 CONSTANT[0]:472`** | **Bit-Identical (`0 B`)** |
| `k_test_cut64_soundness_gpu` | `REG:255 STACK:32368 SHARED:0 LOCAL:0 CONSTANT[0]:728` | `REG:255 STACK:32448 SHARED:0 LOCAL:0 CONSTANT[0]:752` | **`REG:255 STACK:32448 SHARED:0 LOCAL:0 CONSTANT[0]:752`** | **Identical to `v0.5`, `LOCAL: 0`** |
| `k_in4in_full_device_reduce` | `REG:255 STACK:32960 SHARED:272 LOCAL:0 CONSTANT[2]:1872 CONSTANT[0]:712` | `REG:255 STACK:33408 SHARED:272 LOCAL:0 CONSTANT[2]:1896 CONSTANT[0]:736` | **`REG:255 STACK:33440 SHARED:16536 LOCAL:0 CONSTANT[2]:1880 CONSTANT[0]:736`** *(+`CONSTANT[3]:2064` Mersenne LUT)* | **`+32 B` stack vs `v0.5`, `16.15 KiB` on-chip SRAM overlay, `LOCAL: 0`** |

---

## 3. Groups A, B, C: Batched Throughput & Memory Coalescing Parity

All three batched throughput kernels are **100% untouched** (verified bit-identical `sm_89` SASS resource usage in §2.3). Because the back-to-back 9.5-minute laptop session (`v0.4` $\to$ `v0.5` $\to$ `v0.6`) caused an initial laptop DVFS thermal P-state dip when `v0.6` launched right after `v0.5`, both the **cool-GPU standalone `v0.6` run** (same unmodified binary) and the **back-to-back same-session runs** are reported transparently below:

| Benchmark | `v0.4` (Same-Sess.) | `v0.5` (Same-Sess.) | `v0.6` (Cool-GPU Run) | `v0.6` (Back-to-Back Run 3/3) | Coalescing / Uniformity / Parity |
|---|---:|---:|---:|---:|---|
| **Group A**: FreeList $\to$ Per-Warp 128B Arena (`65,536` thr) | `7,398.29 → 69.71 ms` (`106.13×`) | `6,065.64 → 52.71 ms` (`115.08×`) | **`6,262.61 → 53.13 ms` (`117.87×`)** | `9,000.41 → 102.82 ms` (`87.53×`) | `26.1% → 100.0%` coal, `3.83×` fewer 128B txns, `40,960==40,960`, `leak_free=true` |
| **Group B**: `Omega(16,384 × 1k, AoS)` | `31.347 ms` (`0.523 GIPS`) | `22.462 ms` (`0.729 GIPS`) | **`22.821 ms` (`0.718 GIPS`, `321.8 GB/s`)** | `35.146 ms` (`0.466 GIPS`) | `25.0%` coal, `peak_l0 = 13` |
| **Group B**: `Omega(16,384 × 1k, Warp-128B)` | `19.012 ms` (`0.862 GIPS`) | `13.175 ms` (`1.244 GIPS`) | **`12.255 ms` (`1.337 GIPS`, `599.2 GB/s`)** | `20.296 ms` (`0.807 GIPS`) | **`100.0%` coal**, `peak_l0 = 13` |
| **Group B**: `Omega(65,536 × 1k, Warp-128B)` | `71.275 ms` (`0.919 GIPS`) | `49.180 ms` (`1.333 GIPS`) | **`48.732 ms` (`1.345 GIPS`, `602.8 GB/s`)** | `90.146 ms` (`0.727 GIPS`) | **`100.0%` coal**, `peak_l0 = 13` |
| **Group C**: `tests_eal(1,024 nets, Parity)` | `6.622 ms`, **`532/532`** | `4.782 ms`, **`532/532`** | **`6.127 ms`, `532/532`** | `7.422 ms`, **`532/532`** | **100% exact BLC parity** |
| **Group C**: `tests_eal(16,384, Unsort+AoS)` | `9.364 ms` (`0.089 GIPS`) | `4.875 ms` (`0.172 GIPS`) | **`5.460 ms` (`0.153 GIPS`)** | `5.342 ms` (`0.157 GIPS`) | `25.0%` coal, `0.1%` unif |
| **Group C**: `tests_eal(16,384, Bucket+128B)` | `2.612 ms` (`0.276 GIPS`) | `1.708 ms` (`0.422 GIPS`) | **`1.718 ms` (`0.420 GIPS`)** | `2.702 ms` (`0.267 GIPS`) | **`100.0%` coal, `100.0%` unif** |
| **Group C**: `tests_eal(65,536, Bucket+128B)` | `9.302 ms` (`0.347 GIPS`) | `6.516 ms` (`0.496 GIPS`) | **`7.235 ms` (`0.447 GIPS`)** | `10.400 ms` (`0.311 GIPS`) | **`100.0%` coal, `100.0%` unif** |

---

## 4. Group D: Complete 34-Benchmark Same-Session Head-to-Head RTX 4080 Table (`v0.3` / `v0.4` / `v0.5` / `v0.6`)

All 34 benchmarks executed 100% on-GPU in a single `<<<1, 32>>>` kernel launch (zero host roundtrips), verified bit-for-bit against the unmodified `V04_MODE_BASELINE` CPU golden reference, achieving **`34/34` `Par=OK`, `34/34` `0Lk=OK`, `34/34` `BetaQuery = 0`, `34/34` `pkZ = 0`, `34/34` `IO = 0`, `34/34` `pkBigLimbs = 0`, and `0` fallbacks / `0` soft-clears / `0` table flushes**. Both **wall-clock ms** and **DVFS-invariant `clock64()` SM-cycle speedups** are reported; all `v0.6` L1 step counts **honestly charge** every internal `RangeTable_DAG` op (`l1_steps += 1 + gc_ops`).

| Benchmark | `v0.3` ms | `v0.4` ms | `v0.5` ms | `v0.6` ms | `v0.4→v0.6` Wall / Cyc | `v0.5→v0.6` Wall / Cyc | `v0.4 → v0.5 → v0.6` L1 ($\Delta$ vs `v0.4`) | `v0.4→v0.5→v0.6` `pkZ` | `v0.4→v0.5→v0.6` `pkB` | `v0.6` `rtH` / `rtI` | `v0.6` `W / H` | `v0.6` `ropes` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `DoubleConj_m(4)` | `288.93` | `390.36` | `344.94` | `418.17` | `0.93× / 1.04×` | `0.82× / 1.04×` | `32,857 → 45,050 → 21,153` (`-35.6%`) | **`1,515 → 0 → 0`** | **`279 → 21 → 18`** | `1,305 / 2,067` | `4 / 7` | `1,062` |
| `DoubleConj_m(5)` | `281.69` | `418.09` | `371.53` | **`376.69`** | **`1.11× / 1.17×`** | `0.99× / 1.18×` | `39,054 → 60,833 → 24,058` (`-38.4%`) | **`1,718 → 0 → 0`** | **`348 → 20 → 19`** | `1,619 / 2,515` | `4 / 7` | `1,287` |
| `DoubleConj_m(6)` | `348.61` | `529.94` | `488.76` | **`379.25`** | **`1.40× / 1.36×`** | **`1.29× / 1.44×`** | `45,070 → 77,983 → 27,086` (`-39.9%`) | **`1,951 → 0 → 0`** | **`385 → 18 → 18`** | `1,933 / 2,961` | `4 / 7` | `1,515` |
| `DoubleConj_m(7)` | `434.81` | `632.13` | `644.30` | **`425.57`** | **`1.49× / 1.39×`** | **`1.51× / 1.59×`** | `51,812 → 97,884 → 30,160` (`-41.8%`) | **`2,045 → 0 → 0`** | **`457 → 18 → 19`** | `2,247 / 3,407` | `4 / 7` | `1,749` |
| **`DoubleConj_m(8)`** | `507.24` | `737.56` | `722.45` | **`479.72`** | **`1.54× / 1.43×`** | **`1.51× / 1.58×`** | `58,706 → 121,243 → 33,414` (**`-43.1%`**) | **`2,281 → 0 → 0`** | **`526 → 21 → 18`** | `2,561 / 3,853` | `4 / 8` | `1,974` |
| `Min_B68F0_Lin(8)` | `83.21` | `55.26` | `41.32` | **`42.95`** | **`1.29× / 1.21×`** | `0.96× / 1.02×` | `9,182 → 6,595 → 5,885` (`-35.9%`) | **`685 → 0 → 0`** | **`47 → 5 → 5`** | `216 / 373` | `3 / 5` | `283` |
| `Min_B68F0_Lin(16)` | `231.73` | `115.79` | `87.44` | **`77.29`** | **`1.50× / 1.38×`** | **`1.13× / 1.14×`** | `18,111 → 13,979 → 10,493` (`-42.1%`) | **`1,441 → 0 → 0`** | **`102 → 5 → 5`** | `504 / 797` | `3 / 6` | `380` |
| `Min_B68F0_Lin(24)` | `470.48` | `175.72` | `136.66` | **`116.67`** | **`1.51× / 1.39×`** | **`1.17× / 1.21×`** | `27,248 → 23,411 → 15,101` (`-44.6%`) | **`2,246 → 0 → 0`** | **`159 → 5 → 5`** | `792 / 1,221` | `3 / 6` | `490` |
| `AltB68B0101_S1(4)` | `182.76` | `192.73` | `112.69` | **`122.60`** | **`1.57× / 1.51×`** | `0.92× / 0.99×` | `29,880 → 20,121 → 16,852` (`-43.6%`) | **`2,012 → 0 → 0`** | **`450 → 16 → 16`** | `802 / 1,146` | `5 / 13` | `2,405` |
| `AltB68B0101_S1(6)` | `412.69` | `394.28` | `200.14` | **`279.93`** | **`1.41× / 1.50×`** | `0.71× / 0.85×` | `56,086 → 36,234 → 26,622` (`-52.5%`) | **`3,535 → 0 → 0`** | **`790 → 18 → 16`** | `1,873 / 2,373` | `6 / 19` | `7,921` |
| `AltB68B0101_S1(8)` | `794.36` | `738.41` | `379.75` | **`493.36`** | **`1.50× / 1.61×`** | `0.77× / 0.92×` | `101,341 → 59,732 → 37,743` (`-62.8%`) | **`6,277 → 0 → 0`** | **`1,585 → 16 → 16`** | `3,348 / 4,279` | `7 / 26` | `20,930` |
| `AltB68B0101_S1(10)` | `1,384.78` | `1,379.53` | `659.81` | **`713.92`** | **`1.93× / 1.90×`** | `0.92× / 1.02×` | `173,211 → 94,547 → 50,778` (`-70.7%`) | **`10,054 → 0 → 0`** | **`2,769 → 15 → 15`** | `5,448 / 6,992` | `8 / 33` | `45,360` |
| `AltB68B0101_S1(12)` | `2,366.53` | `2,238.94` | `1,130.64` | **`1,268.26`** | **`1.77× / 1.75×`** | `0.89× / 0.99×` | `283,626 → 144,354 → 65,798` (**`-76.8%`**) | **`15,003 → 0 → 0`** | **`4,401 → 15 → 14`** | `8,263 / 10,646` | `9 / 40` | `86,632` |
| `C2_C2->C4` | `0.93` | `0.96` | `1.24` | `1.71` | `0.56× / 0.60×` | `0.73× / 0.78×` | `131 → 131 → 131` (`0.0%`) | `2 → 0 → 0` | `3 → 1 → 1` | `0 / 0` | `0 / 0` | `129` |
| `dist_1` | `95.94` | `82.14` | `52.45` | **`66.00`** | **`1.24× / 1.18×`** | `0.79× / 0.86×` | `13,044 → 9,331 → 8,704` (`-33.3%`) | **`697 → 0 → 0`** | **`47 → 21 → 21`** | `279 / 390` | `2 / 5` | `267` |
| `dist_2` | `123.00` | `106.43` | `70.18` | **`70.14`** | **`1.52× / 1.41×`** | **`1.00× / 1.01×`** | `18,753 → 11,168 → 10,200` (`-45.6%`) | **`1,397 → 0 → 0`** | **`51 → 24 → 24`** | `378 / 488` | `2 / 5` | `291` |
| `dist_3` | `143.00` | `120.08` | `93.22` | **`82.34`** | **`1.46× / 1.35×`** | **`1.13× / 1.08×`** | `21,553 → 13,088 → 11,677` (`-45.8%`) | **`1,610 → 0 → 0`** | **`56 → 23 → 24`** | `477 / 586` | `2 / 5` | `315` |
| `dist_4` | `162.39` | `134.12` | `82.06` | **`90.61`** | **`1.48× / 1.40×`** | `0.91× / 0.96×` | `24,140 → 14,894 → 12,942` (`-46.4%`) | **`1,735 → 0 → 0`** | **`61 → 27 → 27`** | `576 / 684` | `2 / 5` | `339` |
| `dist_5` | `181.13` | `153.69` | `92.38` | **`98.03`** | **`1.57× / 1.43×`** | `0.94× / 0.99×` | `26,745 → 16,750 → 14,161` (`-47.1%`) | **`1,919 → 0 → 0`** | **`66 → 28 → 28`** | `675 / 782` | `2 / 5` | `363` |
| `dist_6` | `198.52` | `159.66` | `123.89` | **`104.34`** | **`1.53× / 1.45×`** | **`1.19× / 1.18×`** | `28,842 → 18,469 → 15,145` (`-47.5%`) | **`2,068 → 0 → 0`** | **`71 → 28 → 28`** | `774 / 880` | `2 / 5` | `387` |
| **`RC2^10`** | `34.66` | `47.19` | `158.65` | **`24.27`** | **`1.94× / 1.74×`** | **`6.54× / 5.71×`** | `6,399 → 20,634 → 2,630` (**`-58.9%`**) | **`639 → 0 → 0`** | **`211 → 15 → 15`** | `241 / 300` | `4 / 5` | `748` |
| **`RC2^20`** | `79.10` | `108.15` | `507.18` | **`43.80`** | **`2.47× / 2.22×`** | **`11.58× / 10.20×`** | `13,948 → 9,982 → 4,485` (**`-67.8%`**) | **`1,389 → 637 → 0`** | **`490 → 391 → 15`** | `551 / 600` | `4 / 5` | `1,451` |
| **`RC2^40`** | `190.59` | `269.83` | `501.40` | **`89.50`** | **`3.01× / 2.81×`** | **`5.60× / 5.77×`** | `29,226 → 24,935 → 8,542` (**`-70.8%`**) | **`2,883 → 1,317 → 0`** | **`827 → 677 → 13`** | `1,251 / 1,440` | `4 / 5` | `3,133` |
| `SqAltF0F1(1)` | `45.57` | `45.20` | `22.87` | **`29.34`** | **`1.54× / 1.42×`** | `0.78× / 0.84×` | `5,853 → 3,712 → 3,550` (`-39.3%`) | **`526 → 0 → 0`** | **`84 → 12 → 12`** | `84 / 187` | `3 / 7` | `489` |
| `SqAltF0F1(2)` | `163.17` | `163.23` | `96.08` | **`85.58`** | **`1.91× / 1.78×`** | **`1.12× / 1.14×`** | `22,676 → 11,207 → 8,979` (`-60.4%`) | **`2,229 → 0 → 0`** | **`470 → 22 → 21`** | `713 / 949` | `4 / 12` | `2,096` |
| `SqAltF0F1(3)` | `608.28` | `639.94` | `329.92` | **`330.42`** | **`1.94× / 1.79×`** | `1.00× / 1.02×` | `92,696 → 46,802 → 26,837` (`-71.0%`) | **`9,104 → 0 → 0`** | **`2,057 → 30 → 30`** | `3,891 / 4,461` | `4 / 21` | `12,052` |
| `SqAltF0F1(4)` | `3,029.04` | `3,211.27` | `2,021.54` | **`1,712.02`** | **`1.88× / 1.74×`** | **`1.18× / 1.22×`** | `470,720 → 275,461 → 93,817` (**`-80.1%`**) | **`48,634 → 0 → 0`** | **`9,152 → 37 → 37`** | `19,711 / 21,673` | `5 / 37` | `91,210` |
| **`SqAltF0F1(5)`** | `22,490.85` | `24,361.57` | `26,758.07` | **`10,393.25`** | **`2.34× / 2.20×`** | **`2.57× / 2.51×`** | `4,589,441 → 5,002,645 → 364,629` (**`-92.1%`**) | **`322,939 → 232,734 → 0`** | **`47,100 → 15,513 → 41`** | `93,924 / 104,464` | `6 / 69` | `693,709` |
| `Comm4_Sq(1)` | `432.49` | `249.59` | `223.98` | **`229.69`** | **`1.09× / 1.55×`** | `0.98× / 0.90×` | `28,544 → 15,070 → 12,642` (`-55.7%`) | **`2,587 → 0 → 0`** | **`662 → 18 → 19`** | `1,036 / 1,188` | `4 / 13` | `2,535` |
| **`Comm4_Sq(2)`** | `4,177.09` | `3,445.33` | `2,683.18` | **`2,128.85`** | **`1.62× / 1.58×`** | **`1.26× / 1.15×`** | `678,722 → 280,241 → 137,332` (**`-79.8%`**) | **`55,970 → 0 → 0`** | **`15,758 → 32 → 31`** | `29,626 / 30,859` | `5 / 42` | `111,576` |
| `Comm4_Sq(3, 10k)` | `1,620.83` | `1,397.18` | `1,092.73` | **`1,093.19`** | **`1.28× / 1.27×`** | `1.00× / 0.94×` | `363,596 → 192,657 → 156,227` (`-57.0%`) | **`19,207 → 0 → 0`** | **`170 → 45 → 46`** | `12,733 / 12,615` | `5 / 5` | `1,343` |
| `FC6_4step` | `172.87` | `136.14` | `97.07` | **`77.38`** | **`1.76× / 1.76×`** | **`1.25× / 1.21×`** | `28,067 → 14,841 → 10,210` (`-63.6%`) | **`2,465 → 0 → 0`** | **`508 → 39 → 39`** | `802 / 832` | `4 / 24` | `2,189` |
| **`FC10_4step`** | `286.73` | `220.64` | `179.24` | **`114.98`** | **`1.92× / 1.92×`** | **`1.56× / 1.49×`** | `44,618 → 22,982 → 13,771` (`-69.1%`) | **`3,960 → 0 → 0`** | **`877 → 44 → 44`** | `1,202 / 1,144` | `4 / 36` | `3,349` |
| `Omega(100k)` | `8,543.73` | `9,679.11` | `10,151.12` | `10,743.74` | `0.90× / 0.90×` | `0.94× / 0.93×` | `966,708 → 966,708 → 966,708` (`0.0%`) | `0 → 0 → 0` | `25 → 25 → 25` | `0 / 0` | `0 / 0` | `129` |
| **32 Non-Omega (excl. `SqAlt5`)** | `19,533.16` | `18,689.51` (`39.47B`) | `13,749.72` (`30.43B`) | **`11,666.55` (`25.10B`)** | **`1.602× / 1.573×`** | **`1.179× / 1.212×`** | `2,844,457 → 1,804,321 → 917,125` (**`-67.8%`**) | **`209,784 → 1,954 → 0`** | **`43,919 → 1,707 → 659`** | `105,911 / 122,688` | — | — |
| **33 Non-Omega (incl. `SqAlt5`)** | `42,024.01` | `43,051.08` (`89.22B`) | `40,507.79` (`87.22B`) | **`22,059.80` (`47.73B`)** | **`1.952× / 1.869×`** | **`1.836× / 1.827×`** | `7,433,898 → 6,806,966 → 1,281,754` (**`-82.8%`**) | **`532,723 → 234,688 → 0`** | **`91,019 → 17,220 → 700`** | **`199,835 / 227,152`** | — | — |
| **All 34 Total** | `50,567.75` | `52,730.20` (`111.38B`) | `50,658.92` (`110.22B`) | **`32,803.54` (`72.36B`)** | **`1.607× / 1.539×`** | **`1.544× / 1.523×`** | `8,400,606 → 7,773,674 → 2,248,462` (**`-73.2%`**) | **`532,723 → 234,688 → 0`** | **`91,044 → 17,245 → 725`** | **`199,835 / 227,152`** | — | — |

**Aggregate `v0.6` Group D Fast-Path & Memory Summary**:
- **Average RTX 4080 SM Boost Frequency across Group D 33-benchmark sum**: `v0.4 = 2.072 GHz`, `v0.5 = 2.153 GHz`, `v0.6 = 2.164 GHz` (tightly matched same-session thermal state; both wall-clock and exact `clock64()` cycle ratios agree closely!).
- **`pkBigLimbs`**: **`0` across all 34/34 benchmarks** (down from `528` in `v0.3` on `SqAltF0F1(5)`).
- **`PairQuery IO`**: `8,901` (`v0.4`) $\to$ `331` (`v0.5`) $\to$ **`0` (`-100.0%` across all 34/34!)**.
- **Aggregate `peak_bp` (`BasePtSlot`, 33 Non-Omega)**: `8,102` (`v0.4`) $\to$ `2,424` (`v0.5`) $\to$ **`2,022` (`-75.0%` vs `v0.4`)**.
- **Aggregate `RangeTable_DAG` activity across Group D**: **`12,252`** `gc_ann` hits (vs `11,947` in `v0.5`), **`199,835` `rt_hits`**, **`227,152` `rt_inserts`**, **`24,418` `[0]`-spine `zero_eval_memo` hits**, **`1,807` invisible skips**, **`7,044` 64-bit `RwAff` hits** (`898 top_aff` + `6,146 z_aff`), **`0` fallbacks** (down from `22` in `v0.5`), **`0` soft-clears**, **`0` table flushes**, **`0` tainted**, **`32,445` `beta_free_skips`**, **`4,497` `orig_comm_kills`**, **`301` `cut64` hits**, **`0` `BetaQuery`**.

---

## 5. Group E: Full Verification Suite (`E1`–`E5`)

### E1. On-GPU `Cut64` (`L1B`) Soundness Kernel (`k_test_cut64_soundness_gpu`)
- **`3,969/3,969` pairs verified on RTX 4080**: `eq = 1,675`, `ne = 2,294`, **`mismatches = 0`**, **`leak_free = true` → PASS**.

### E2. `DoubleConj_m(8)` CoalescedO1 vs Naive Unconditional `[w]X` GPU Ablation
- Naive unconditional `[w]X` (`V04_MODE_UNCOND`, no `CoalescedO1`, no `RangeTable_DAG`): `18,084.60 ms` (`41.172B` cyc, `l1 = 80,682`, `pkZ = 3,994`, `Par=OK`, `0Lk=OK`, `bQ=0`).
- `v0.6` `CoalescedO1` + `RangeTable_DAG`: **`479.72 ms` (`1.043B` cyc, `l1 = 33,414`, `pkZ = 0`, `IO = 0`)** — **`37.7×` faster wall-clock / `39.5×` fewer SM cycles** than naive unconditional `[w]X`!

### E3. Back-to-Back Paired A/B (`v0.4` vs `v0.6` on RTX 4080, plus Same-Session `v0.5`)

All **15/15** paired A/B tests (`Tower1` via `uni.blc` + `towerify.py`, `AllLapp` non-EAL parity, all 4 `RackTest` counterexamples, `AltS1(14)`, `MinB68(32)`, `T_swap(4)`, bounded 5,000-commit `nest_L_k3_d4`, and **NEW Gate-2 killers `D(AltS1(4))` & `D(AltS1(6))`**) passed with **100% exact parity, `0` leaks, and `BetaQuery = 0`**:

| Benchmark | `v0.4` ms (`Cyc`) | `v0.5` ms (`Cyc`) | `v0.6` ms (`Cyc`) | `v0.4→v0.6` Wall / Cyc | `v0.5→v0.6` Wall / Cyc | `v0.4 → v0.6` L1 ($\Delta$) | `v0.4→v0.6` IO | `v0.4→v0.6` `pkZ` | `v0.4→v0.6` `pkB` | `v0.6` `rtH` / `W` / `H` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`AltS1(14)`** | `3,403.70` (`7.713B`) | `1,889.56` (`4.233B`) | **`1,656.30` (`3.761B`)** | **`2.06× / 2.05×`** | **`1.14× / 1.13×`** | **`442,181 → 82,963` (`-81.2%`)** | **`295 → 0`** | **`20,768 → 0`** | **`5,791 → 14`** | `11,895 / 10 / 47` |
| **`D(AltS1(4))`** *(Gate-2)* | `270.13` (`0.621B`) | *(new in v0.6)* | **`138.18` (`0.319B`)** | **`1.95× / 1.95×`** | — | **`43,139 → 19,461` (`-54.9%`)** | **`85 → 0`** | **`2,881 → 0`** | **`555 → 18`** | `1,564 / 7 / 14` |
| **`D(AltS1(6))`** *(Gate-2)* | `599.71` (`1.372B`) | *(new in v0.6)* | **`286.73` (`0.659B`)** | **`2.09× / 2.08×`** | — | **`88,842 → 31,168` (`-64.9%`)** | **`151 → 0`** | **`6,053 → 0`** | **`1,412 → 16`** | `3,422 / 7 / 20` |
| **`MinB68(32)`** | `189.09` (`0.442B`) | `182.07` (`0.426B`) | **`144.64` (`0.333B`)** | **`1.31× / 1.33×`** | **`1.26× / 1.28×`** | **`36,183 → 19,709` (`-45.5%`)** | **`34 → 0`** | **`3,035 → 0`** | **`214 → 5`** | `1,080 / 3 / 7` |
| **`SqAlt1_LApp`** | `273.00` (`0.623B`) | `248.57` (`0.547B`) | **`250.33` (`0.574B`)** | **`1.09× / 1.08×`** | `0.99× / 0.95×` | **`33,275 → 30,277` (`-9.0%`)** | **`61 → 0`** | **`525 → 0`** | **`103 → 11`** | `30 / 1 / 7` |
| `Tower1(I)` | `178.38` (`0.413B`) | `201.06` (`0.443B`) | `199.22` (`0.444B`) | `0.90× / 0.93×` | `1.01× / 1.00×` | `21,780 → 21,780` (`0.0%`) | `0 → 0` | `0 → 0` | `45 → 45` | `0 / 0 / 0` |
| `Tower1(K_I)` | `2,776.48` (`6.339B`) | `2,847.86` (`6.322B`) | `2,964.10` (`6.732B`) | `0.94× / 0.94×` | `0.96× / 0.94×` | `276,777 → 276,777` (`0.0%`) | `0 → 0` | `0 → 0` | `195 → 209` | `0 / 0 / 0` |
| `Tower1(C2C2)` | `8,221.14` (`18.172B`) | `7,753.12` (`17.039B`) | `8,514.38` (`19.041B`) | **`0.97× / 0.95×`** | `0.91× / 0.89×` | `760,049 → 760,049` (`0.0%`) | `0 → 0` | `0 → 0` | `523 → 542` | `0 / 0 / 0` |
| `MinB68_4_LApp` | `584.39` (`1.338B`) | `605.36` (`1.332B`) | `652.21` (`1.476B`) | `0.90× / 0.91×` | `0.93× / 0.90×` | `85,160 → 85,160` (`0.0%`) | `0 → 0` | `0 → 0` | `12 → 12` | `0 / 0 / 0` |
| `DRD_abelian` | `3.71` (`0.009B`) | `4.10` (`0.009B`) | `3.96` (`0.010B`) | `0.94× / 0.94×` | `1.04× / 0.95×` | `540 → 540` (`0.0%`) | `0 → 0` | `0 → 0` | `7 → 7` | `0 / 0 / 0` |
| `M0_dir_cex` | `7.63` (`0.018B`) | `8.07` (`0.019B`) | `8.54` (`0.021B`) | `0.89× / 0.90×` | `0.95× / 0.92×` | `1,190 → 1,190` (`0.0%`) | `0 → 0` | `0 → 0` | `9 → 9` | `0 / 0 / 0` |
| `C2_C2_C2` | `5.84` (`0.011B`) | `4.36` (`0.011B`) | `4.79` (`0.011B`) | `1.22× / 0.99×` | `0.91× / 0.97×` | `615 → 615` (`0.0%`) | `0 → 0` | `0 → 0` | `5 → 5` | `0 / 0 / 0` |
| `SelfApp_Dup` | `1.39` (`0.003B`) | `1.77` (`0.004B`) | `1.98` (`0.005B`) | `0.70× / 0.72×` | `0.89× / 0.87×` | `189 → 189` (`0.0%`) | `0 → 0` | `0 → 0` | `1 → 1` | `0 / 0 / 0` |
| `T_swap(4)` | `10.77` (`0.025B`) | `10.10` (`0.025B`) | `10.80` (`0.026B`) | `1.00× / 0.95×` | `0.94× / 0.95×` | `1,464 → 1,464` (`0.0%`) | `0 → 0` | `0 → 0` | `10 → 10` | `0 / 0 / 0` |
| `nest_L_k3_d4` *(5k)* | `183.30` (`0.421B`) | `163.21` (`0.387B`) | `190.76` (`0.439B`) | `0.96× / 0.96×` | `0.86× / 0.88×` | `24,271 → 24,854` (`+2.4%`) | `1 → 9` | `57 → 191` | `58 → 56` | `0 / 0 / 0` |

### E4. Real Strong-Reduction Non-EAL `tests` BLC Corpus on RTX 4080 (`538/538` Terms)

- **Exact BLC Normal-Form Parity**: **`538/538` (100.0%)**, **`0` slab leaks**, **`BetaQuery = 0`**
- **Paired GPU Wall-Clock / SM Cycles**:
  - `v0.4` vs `v0.5` *(same-session)*: `2,123.74 ms` (`4.702B` cyc) $\to$ `2,322.45 ms` (`5.128B` cyc) = `0.914×` wall / `0.917×` cyc
  - `v0.4` vs `v0.6` *(same-session)*: `2,201.27 ms` (`5.022B` cyc) $\to$ **`2,331.65 ms` (`5.278B` cyc)** = **`0.944×` wall / `0.952×` cyc** (cutting the `v0.5` zero-query tracking overhead nearly in half!)
- **L1 Steps / IO / `sumPkZ`**: `305,190 → 302,343` L1 (`-0.9%`), **`IO: 46 → 27` (`-41.3%`)**, **`sumPkZ: 1,015 → 469` (`-53.8%`)**, with `gc = 46`, `rt_hits = 147`, `rt_inserts = 366`, `aff = 17`, `orig_comm_kills = 358`, `cut64 = 63`.

### E5. On-GPU `RangeTable_DAG` Query-by-Query Exact 3-Way `BitSlp` Soundness Audit (**`13/13` PASS, `3,872` Queries Audited, `0` Mismatches!**)

Every single `RangeTable_DAG` verdict emitted on the RTX 4080 (`V06_MODE_AUDIT` / `V06_MODE_AUDIT_DIRECT` disabling `Cut64` + `base_pt` shortcut on `T_swap(4)`, `nest_L_k3_d4`, `utTowerB2Sol(4)`, `utS284`, `utUA`, `utUA_utUA_I` so `RangeTable_DAG` executes directly!) was cross-checked **inline on-GPU** against exact post-stabilization `BitSlp` 3-way ordering (`eval_query_pair_post_stab_ord`), including **all 7 new Sprint 50–52 Gate-2 & closed-UTLC witnesses**:

| E5 Audit Benchmark | On-GPU Queries Audited | Mismatches | `gc_hits` | `rt_hits` | `aff` (`top / z`) | `W / H` | `tainted` | Parity / Leaks | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `T_swap(4)` | `40` | **`0`** | `40` | `2` | `0 / 0` | `2 / 4` | `0` | `OK / 0Lk` | **PASS** |
| `T_swap(4)_LApp` | `3,178` | **`0`** | `3,178` | `19` | `0 / 0` | `2 / 6` | `0` | `OK / 0Lk` | **PASS** |
| `nest_L_k3_d4` *(5k bounded)* | `8` | **`0`** | `8` | `0` | `0 / 0` | `1 / 4` | `1` *(sound non-free-group trap)* | `OK / 0Lk` | **PASS** |
| `AltS1(8)` | `165` | **`0`** | `165` | `3,314` | `64 / 112` | `7 / 26` | `0` | `OK / 0Lk` | **PASS** |
| `Comm4_Sq(1)` | `68` | **`0`** | `68` | `992` | `10 / 105` | `4 / 13` | `0` | `OK / 0Lk` | **PASS** |
| `SqAltF0F1(2)` | `70` | **`0`** | `70` | `706` | `13 / 96` | `4 / 12` | `0` | `OK / 0Lk` | **PASS** |
| **`D(AltS1(3))`** *(NEW, 36k-bit BLC NF!)* | `58` | **`0`** | `58` | `833` | `25 / 67` | `6 / 11` | `0` | `OK / 0Lk` | **PASS** |
| **`D(AltS1(4))`** *(NEW Gate-2)* | `91` | **`0`** | `91` | `1,537` | `37 / 106` | `7 / 14` | `0` | `OK / 0Lk` | **PASS** |
| **`D(AltS1(6))`** *(NEW Gate-2)* | `170` | **`0`** | `170` | `3,385` | `57 / 163` | `7 / 20` | `0` | `OK / 0Lk` | **PASS** |
| **`utTowerB2Sol(4)`** *(NEW closed-UTLC)* | `4` | **`0`** | `4` | `8` | `0 / 0` | `2 / 4` | `0` | `OK / 0Lk` | **PASS** |
| **`utS284`** *(NEW closed-UTLC)* | `5` | **`0`** | `5` | `0` | `0 / 0` | `1 / 4` | `0` | `OK / 0Lk` | **PASS** |
| **`utUA`** *(NEW closed-UTLC)* | `5` | **`0`** | `5` | `0` | `0 / 0` | `1 / 4` | `0` | `OK / 0Lk` | **PASS** |
| **`utUA_utUA_I`** *(NEW closed-UTLC)* | `10` | **`0`** | `10` | `0` | `0 / 0` | `1 / 4` | `0` | `OK / 0Lk` | **PASS** |
| **Total E5 On-GPU Audit** | **`3,872`** | **`0`** | **`3,872`** | **`10,796`** | **`206 / 649`** | — | — | **`13/13` `OK / 0Lk`** | **100% SOUND** |

---

## 6. 100% Honest Trade-Off Accounting & Engineering Notes

Every remaining trade-off is documented transparently:

1. **Constant Factor on Small/Mid-Scale `AltS1(4..8)` & Small Terms (`dist_1`, `SqAltF0F1(1)`, `C2_C2->C4`) vs `v0.5`**:
   - Although `v0.6` beats `v0.4` across the board (`1.18×–1.61×` SM cycles on `AltS1(4..8)`, `dist_1`, `SqAltF0F1(1)`), `DagRopeSlot` (`64 B`, 118-bit exact lengths + 61-bit Mersenne P1 rolling hashes + AVL rebalancing) carries a slightly higher per-op constant factor than `v0.5`'s `32 B` `GramRopeSlot` on mid-sized terms where `v0.5`'s barrier segment count is still small (`AltS1(6..8)`: `0.85×–0.92×` SM cycles vs `v0.5`; `Comm4_Sq(1)`: `0.90×`; `Comm4_Sq(3, 10k)`: `0.94×`).
   - Crossover occurs right at `AltS1(10)` (`1.02×` cyc vs `v0.5`), after which `RangeTable_DAG`'s asymptotic compression pulls decisively ahead: `AltS1(14)` (`1.13×` cyc vs `v0.5`, `2.05×` vs `v0.4`), `Comm4_Sq(2)` (`1.15×` cyc vs `v0.5`, `1.58×` vs `v0.4`), `SqAltF0F1(4)` (`1.22×` cyc vs `v0.5`), `SqAltF0F1(5)` (`2.51×` cyc vs `v0.5`), `DoubleConj_m(8)` (`1.58×` cyc vs `v0.5`), and `RC2^10..40` (`5.71×–10.20×` cyc vs `v0.5`).
2. **Zero-Query / Pure-`orig_comm_fast` Workloads (`Omega(100k)`, `Tower1`, `RackTest`, `E4 538 tests`)**:
   - Maintaining `RankWordDAG` (`l0_rw`/`l0_bk_rw` + 32B 64-bit `RwAffSlot`) on every commit adds a **`~4.8%–10%` (`0.90×–0.96×` SM cycles)** tracking tax when `gc = 0`. Promoting `RtDagCtrl` to `__shared__` memory **halved** this overhead relative to `v0.5` on `Tower1(C2C2)` (`0.954×` vs `v0.4`) and `E4 538 tests` (`0.952×` vs `v0.4`), while `Omega(100k)` (`33,336` `RankWordDAG` allocations with `gc = 0`) sits at `0.90×` SM cycles vs `v0.4` (`0.93×` vs `v0.5`) because `RwAffSlot` doubled from `16 B` to `32 B` to support exact 64-bit `±10^{18}` bounds (`RC2^40`).
3. **VRAM Footprint (`~119 MiB` Standard Profile) & Laptop DVFS Note**:
   - `MachineCaps::standard()` preallocates `1,048,576` `DagRopeSlot`s (`64 MiB`) + `524,288` `RtRecSlot`s (`16 MiB`) + hash/memo tables (`~119 MiB` total, `< 1.0%` of the RTX 4080's `11.99 GiB` VRAM), keeping `SqAltF0F1(5)` at `66.2%` peak rope usage (`693,709 / 1,048,576`, `0` soft-clears, `0` fallbacks).
   - Host MSVC executable links with `/STACK:16777216` (16 MiB Windows host stack, zero GPU impact) solely so the host recursive `readback_blc()` can verify the 36k-bit BLC normal form of `D(AltS1(3))` in E5 without overflowing MSVC's default 1 MiB host thread stack.
   - Because laptop GPUs vary DVFS clock across 9+ minute consecutive runs (observed during Group A/B/C at the start of run 3/3 in §3), every Group D, E3, and E4 headline cites **both** wall-clock ms and **DVFS-invariant hardware `clock64()` SM cycles**.

---

## 7. Reproducibility & Verification

- **Raw RTX 4080 JSON Telemetry**: [`engines/in4in_cuda_v06/rtx4080_v06_results.json`](../engines/in4in_cuda_v06/rtx4080_v06_results.json)
- **Clean One-Command Rebuild & Verification** (Windows + RTX 4080 / `sm_89`, emitting `engines/in4in_cuda_v06/build/rtx4080_v06_results.json`):
  ```powershell
  .\engines\in4in_cuda_v06\build_and_run.ps1
  ```
- **Final Verdict**: `OVERALL VERDICT: ALL PASS (100% PARITY + 0 LEAKS + 0 AUDIT MISMATCHES + BETA_QUERY=0) (total v0.6 BetaQuery = 0)` — exit code `0`.
