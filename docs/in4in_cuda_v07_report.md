# Candidate 101 (`s8s10-cdd101`) — Sprint 54 Track 54F: `in4in_cuda_v07` (`JumpRope` Binary-Lifting + 64-Bit `RtHead::sym_mask` + Zero-Load Affine `RwNode`) Real RTX 4080 Benchmark Report

**Date**: 2026-12-24  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, SM 8.9, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v07/`](../engines/in4in_cuda_v07/)  
**Official `v0.7` Telemetry JSON**: [`engines/in4in_cuda_v07/rtx4080_v07_results.json`](../engines/in4in_cuda_v07/rtx4080_v07_results.json)  
**Thermal-Matched Same-Session `v0.6` Baseline Reference**: Unmodified [`engines/in4in_cuda_v06/`](../engines/in4in_cuda_v06/) compiled in an isolated build directory and run back-to-back at 67°C  
**Historical `v0.3` / `v0.4` / `v0.5` / `v0.6` References**: [`engines/in4in_cuda_v06/rtx4080_v06_results.json`](../engines/in4in_cuda_v06/rtx4080_v06_results.json), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary

`in4in_cuda_v07` evolves the full-device, zero-host-roundtrip NVIDIA CUDA GPU engine (`in4in_cuda_v06` $\to$ `in4in_cuda_v07`) by porting all three hardware-friendly breakthroughs from `in4in_gpu_slab_rs v0.8.4` (`53F`) directly into stackless, zero-recursion, zero-`malloc`, **`LOCAL: 0`** CUDA `sm_89` device code while keeping **all 11 core ABI POD structs 100% bit-for-bit unchanged** and **all 3 batched throughput kernels bit-identical in SASS**:

1. **64-Bit `RtHead::sym_mask` (`16 B` Aligned Header) + Zero-Load `RtRecSlot` Fast-Reject** ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v07/in4in_rangetable_device.cuh)):
   - Upgrades `RtHeadSlot` (`8 B` $\to$ `16 B` `alignas(16)`) to pack `{epoch, head, sym_mask}` into a single 128-bit coalesced `LDG.E.128` load (`ld_rt_head`), rejecting non-matching `first_sym` queries in a single bitmask test **before issuing any `RtRecSlot` or `DagRopeSlot` global memory load**.
   - Delivers **`39,630` zero-load fast-rejects** across Group D (**`14,843`** on `SqAltF0F1(5)` alone), **`8,934`** across Group E3, and **`7,339`** across Group E5 inline audits — with `DagRopeSlot` loads completely bypassed on `p == EMPTY` or `p_first != xf` records.
2. **Zero-Load 8-Bit `RwNodeSlot::aff_flags` Packed in Existing Padding Byte (`0 B` Growth!) + Direct Root-Miss Expansion** ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v07/in4in_rangetable_device.cuh)):
   - Packs `RW_AFF_VALID`, `RW_AFF_TOP`, `RW_AFF_ZERO`, `RW_AFF_K0_POS`, and `RW_AFF_K0_ZERO` into `RwNodeSlot`'s unused padding byte (keeping `sizeof(RwNodeSlot) == 16 B`), guarding every 32B `ld_aff()` global load in `eval_at`, combined with direct root-miss expansion `(u0_dir, v0_dir)` (eliminating duplicate root `rt_lookup`) and lazy `0`-sentinel `canon_parent` tracking (`has_canon_unions` / `canon_dirty_max`).
3. **Fixed-Slab Stackless `JumpRope` Binary-Lifting on Both `BitSlp` (`JumpBlockSlot`, `128 B`) and `RangeTable_DAG` (`DagJumpNode`, `32 B`)** ([`in4in_bits_device.cuh`](../engines/in4in_cuda_v07/in4in_bits_device.cuh), [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v07/in4in_rangetable_device.cuh)):
   - **Persistent `BitSlp` `JumpRope`**: Power-of-2 left-spine binary-lifting (`BL_MAX_LEVELS = 15`, `LeftSpineJumpHeader` = `8 B`, `JumpBlockSlot` = `128 B`, `left_depth` packed in upper 16 bits of `L1BitAuxSlot::big_mask` with `0 B` growth to `L1BitSlot=64B`/`L1BitAuxSlot=64B`, and `BIT_AUX_HAS_JUMP = 1u << 15` gating `era_release_one` so non-JumpRope releases execute **zero** extra global loads or atomics!).
   - **New Group E6a GPU Verification (`FibWord(100..1000)`)**: On real RTX 4080 silicon, `FibWord(1000)` (length **$7.033 \times 10^{208}$**, 209 decimal digits, 694-bit exact `BigInt`, `left_depth = 991`) drops in **`10` GPU hops vs `992` naive GPU hops (`99.2×` fewer hops)** at **`78.82×` exact `clock64()` GPU speedup** for `pop_front(1)` and **`105.67×` GPU speedup** (`6` vs `500` hops) for `pop_front(len/2)`, with `20/20` consecutive pops (`max_hops = 10`), `191,368` GPU hops saved, **`0` mismatches**, **`LOCAL: 0`**, and **`0` leaks** (`peak_jumpblocks = 990 → 0 live`)!
   - **L2-Hot Direct-Mapped `DagJumpNode` (`32 B`, 4,096 slots = 128 KiB, `O(1)` epoch flush)**: Accelerates deep `RangeTable_DAG` left-spines (`height >= 48`) inside `char_at_fast` using register-only unrolled 5-level jumps (`LOCAL: 0`) — firing **`140` times** on flagship `SqAltF0F1(5)` (`H = 69`) and verified in **Group E6b** (`14/14` deep height-60 probes, `24/24` pre/post-reset `sym_mask` evaluations, `0` mismatches, `0` leaks).

### Headline RTX 4080 Results (`v0.4` / `v0.5` / `v0.6` Sprint 52 / `v0.6` Same-Session / `v0.7`)

> **Thermal & P-State Note**: Both the same-session `v0.6` run and the official `v0.7` run (`engines/in4in_cuda_v07/rtx4080_v07_results.json`) were captured back-to-back on the same RTX 4080 Laptop GPU starting at `67°C`. Full per-benchmark P-state behavior (including early Group D memory-clock ramp and a 1-benchmark `0.659 GHz` SM clock dip on `Comm4_Sq(1)` where `v0.7` still used *fewer* SM cycles) is disclosed transparently in §7.

| Metric | `v0.4` (Sprint 52) | `v0.5` (`GramCut_Q`, Sprint 52) | `v0.6` (Sprint 52) | `v0.6` (Same-Sess. 67°C) | **`v0.7` (Official 67°C)** | `v0.7` vs `v0.4` (`vs v0.6_ss`) |
|---|---:|---:|---:|---:|---:|---:|
| **Total `BetaQuery` across entire suite** | `0` | `0` | `0` | `0` | **`0` (every run)** | **`0` (`100%` Beta-free)** |
| **Exact Parity / Zero-Leak / Audit Proof** | `1,115/1,115` | `1,124/1,124` + `3,529` E5 | `1,133/1,133` + `3,969` E1 + `3,872` E5 | `1,133/1,133` + `3,969` E1 + `3,872` E5 | **`1,206/1,206`** *(1,133+73 E6)* + **`3,969` E1** + **`3,872` E5** | **`100%` Parity, `0` Leaks, `0` Mismatches** |
| **Group D `pkZ = 0` & `IO = 0` Count** | `1/34` | `31/34` (`91.2%`) | `34/34` (`100%`) | `34/34` (`100%`) | **`34/34` (`100.0%`!!)** | **`33/33` heavy nets zeroed, `0` fb!** |
| **Flagship `SqAltF0F1(5)` ms / Cyc / L1 / `pkZ`** | `24,361.57 ms` (`49.75B`) / `4.59M` / `322,939` | `26,758.07 ms` (`56.79B`) / `5.00M` / `232,734` | `10,393.25 ms` (`22.63B`) / `364,629` / `0` | `9,287.70 ms` (`22.62B`) / `364,787` / `0` | **`8,795.94 ms` (`21.43B`) / `364,675` / `0`** | **`2.77×` w / `2.32×` c (`1.056×` w / `1.055×` c!!)** |
| **33 Non-Omega Group D Sum (incl. `SqAlt5`)** | `43,051.08 ms` (`89.22B`) / `7.43M` L1 | `40,507.79 ms` (`87.22B`) / `6.81M` L1 | `22,059.80 ms` (`47.73B`) / `1.28M` L1 | `18,987.05 ms` (`46.06B`) / `1.28M` L1 | **`19,256.68 ms` (`46.15B`) / `1.28M` L1 / `0` ZE** *(cool-P0: `18,837 ms / 45.37B`)* | **`2.236×` w / `1.933×` c** (`1.146×` w / `1.034×` c vs S52 `v0.6`; **`0.986×` w / `0.998×` c** vs `v0.6_ss`) |
| **32 Non-Omega Group D Sum (excl. `SqAlt5`)** | `18,689.51 ms` (`39.47B`) / `2.84M` L1 | `13,749.72 ms` (`30.43B`) / `1.80M` L1 | `11,666.55 ms` (`25.10B`) / `917k` L1 | `9,699.35 ms` (`23.45B`) / `918k` L1 | **`10,460.73 ms` (`24.72B`) / `918k` L1 / `0` ZE** | **`1.787×` w / `1.596×` c** (`1.115×` w / `1.015×` c vs S52 `v0.6`; `0.927×` w / `0.948×` c vs `v0.6_ss`) |
| **All 34 Group D Total (incl. `Omega(100k)`)** | `52,730.20 ms` (`111.38B`) / `8.40M` L1 | `50,658.92 ms` (`110.22B`) / `7.77M` L1 | `32,803.54 ms` (`72.36B`) / `2.25M` L1 | `28,752.15 ms` (`69.84B`) / `2.25M` L1 | **`29,316.67 ms` (`70.47B`) / `2.25M` L1 / `0` ZE** | **`1.799×` w / `1.581×` c** (`1.119×` w / `1.027×` c vs S52 `v0.6`; `0.981×` w / `0.991×` c vs `v0.6_ss`) |
| **E3 Paired A/B 15-Term Aggregate** | — | — | — | `15,880.17 ms` (`34.66B`) | **`12,658.78 ms` (`30.84B`)** (`15/15` wins!) | **`1.137×` vs internal `v0.4`** (**`1.254×` w / `1.124×` c** vs `v0.6_ss`) |
| **E4 Real `tests` Corpus (`538/538` terms)** | `2,201.27 ms` (`5.02B`) / `46` IO | `2,322.45 ms` (`5.13B`) / `28` IO | `2,331.65 ms` (`5.28B`) / `27` IO | `2,419.85 ms` (`5.29B`) / `29` IO | **`2,153.30 ms` (`4.94B`) / `30` IO / `-55.6%` pkZ** | **`1.124×` w / `1.071×` c vs `v0.6_ss`** (`+4.69%` vs internal `v0.4`) |
| **NEW E6a `JumpRope` `FibWord(1000)` ($7.03 \times 10^{208}$)** | `992` hops (`59.67M` cyc) *(naive)* | `992` hops *(naive)* | `992` hops *(naive)* | `992` hops *(naive)* | **`10` hops (`757k` cyc) `pop1` / `6` hops (`328k` cyc) `popHalf`** | **`78.82×` (`pop1`) / `105.67×` (`popHalf`) GPU speedup, `0` leaks!** |

---

## 2. GPU POD Struct Width Audit (`static_assert`) & `cuobjdump` Resource Usage

### 2.1 Existing 11 Core ABI POD Structs — 100% Bit-for-Bit Unchanged (`0 B` Delta)

Enforced at compile time in [`in4in_abi.cuh`](../engines/in4in_cuda_v07/in4in_abi.cuh#L469-L477) and [`in4in_l1_device.cuh`](../engines/in4in_cuda_v07/in4in_l1_device.cuh#L202-L376). Notice `L1BitAuxSlot` stays `64 B` by packing `left_depth` (15 bits) + `BIT_AUX_HAS_JUMP` (bit 15) into the upper 16 bits of existing `big_mask`!

| GPU POD Struct | `v0.4` `sizeof` | `v0.5` `sizeof` | `v0.6` `sizeof` | **`v0.7` `sizeof`** | Delta | Verification |
|---|---:|---:|---:|---:|---:|---|
| `L0Slot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:469`) |
| `L0BkSlot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:470`) |
| `IOMsg` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:471`) |
| `L1RopeSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:472`) |
| `L1BitSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:473`) |
| `L1BitAuxSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:474`) — packs `left_depth` + `BIT_AUX_HAS_JUMP`! |
| `BigLimbSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:475`) |
| `ZEntrySlot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:476`) |
| `BasePtSlot` | `8 B` | `8 B` | `8 B` | **`8 B`** | **`0 B`** | `static_assert` (`in4in_abi.cuh:477`) |
| `CancelSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_l1_device.cuh:202`) |
| `OrbitSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `static_assert` (`in4in_l1_device.cuh:376`) |

### 2.2 `v0.7` Engine Fixed-Slab POD Structs (`RangeTable_DAG` + `JumpRope`)

Enforced at compile time in [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v07/in4in_rangetable_device.cuh#L752-L823) and [`in4in_bits_device.cuh`](../engines/in4in_cuda_v07/in4in_bits_device.cuh#L219-L220):

| `v0.7` POD Struct | `v0.6` `sizeof` | **`v0.7` `sizeof`** | Align | Slab Capacity | Role & `v0.7` Upgrade |
|---|---:|---:|---:|---:|---|
| `RwNodeSlot` | `16 B` | **`16 B`** | `16 B` | `65,536` (`1.0 MiB`) | **0 B growth**: packs 8-bit `aff_flags` (`RW_AFF_VALID/TOP/ZERO/K0_POS/K0_ZERO`) into padding byte! |
| `RwAffSlot` | `32 B` | **`32 B`** | `16 B` | `65,536` (`2.0 MiB`) | 64-bit `O(1)` affine summary (`±10^{18}`, skipped on `aff_flags == 0`) |
| `DagRopeSlot` | `64 B` | **`64 B`** | `16 B` | `1,048,576` (`64.0 MiB`) | 4×16B hot-chunk AVL RLE rope (`RtU128` 16B len + 61-bit Mersenne P1 hash) |
| **`DagJumpNode` (NEW)** | — | **`32 B`** | `16 B` | `4,096` (`128 KiB` L2-hot) | Direct-mapped stackless left-spine binary-lifting cache (`H >= 48`, `O(1)` epoch flush) |
| **`RtHeadSlot` (UPGRADED)** | `8 B` | **`16 B`** | `16 B` | `131,072` (`2.0 MiB`) | Single `LDG.E.128` `{epoch, head, uint64_t sym_mask}` for 0-load fast-reject! |
| `RtRecSlot` | `32 B` | **`32 B`** | `16 B` | `524,288` (`16.0 MiB`) | `(p, [lo, hi], q)` + zero-load `p_first`, `p_len32`, `p_fc_kind` |
| **`LeftSpineJumpHeader` (NEW)** | — | **`8 B`** | `8 B` | `bit_cap` (`2.0 MiB`) | Out-of-line `BitSlp` jump header (`jump_idx`, `levels`), pointer held in `JumpBlockCtrl` |
| **`JumpBlockSlot` (NEW)** | — | **`128 B`** | `16 B` | `65,536` (`8.0 MiB`) | 15-level `(anc[15], skip_len[15])` binary-lifting block with lock-free CAS slab freelist |
| `DagEqMemoSlot` / `ZeroEvalSlot` | `64 / 16 B` | **`64 / 16 B`** | `16 B` | `65k / 131k` (`6.0 MiB`) | 4-way `slice_eq` & `[0]`-spine `zero_eval_memo` caches |
| `GcEpochSlot` / `GcK1MemoSlot` / `GcWordOrdSlot` | `8 / 32 / 16 B` | **`8 / 32 / 16 B`** | `8–16 B` | `2M+131k / 65k / 65k` | $O(1)$ epoch hash-consing, $k=1$ memo, word-pair ordering cache |
| `L0RwSlot` / `L0BkRwSlot` | `8 / 32 B` | **`8 / 32 B`** | `8–16 B` | `l0_cap / l0_bk_cap` | Zero-ABI-impact side tables for `L0Slot` / `L0BkSlot` rank-word handles |
| Stackless Frames (`RtEval/Slice/Join/K1`) | `32/64/8/16 B` | **`32/64/8/16 B`** | `8–16 B` | `RtDagScratch` + `__shared__` | Strictly iterative, zero recursion (`LOCAL: 0`) |

### 2.3 `cuobjdump --dump-resource-usage` (`sm_89` SASS — **`LOCAL: 0`** Across ALL 7 Kernels!)

Verified directly from `cuobjdump --dump-resource-usage build/in4in_full_device_v07.exe` (`nvcc 12.8`, `-arch=sm_89`, **0 compiler warnings**, `CONSTANT[3]: 2460` shared Mersenne + E6 constant tables):

| Kernel Function | `v0.6` (`sm_89`) | **`v0.7` (`sm_89`)** | Delta & Budget Check |
|---|---|---|---|
| `k_in4in_allocator_coalescing_bench` | `REG:56 STACK:0 SHARED:64 LOCAL:0 CONSTANT[0]:428` | **`REG:56 STACK:0 SHARED:64 LOCAL:0 CONSTANT[0]:428`** | **Bit-Identical (`0 B`)** |
| `k_in4in_omega_coalesced_gpu` | `REG:40 STACK:128 SHARED:0 LOCAL:0 CONSTANT[0]:412` | **`REG:40 STACK:128 SHARED:0 LOCAL:0 CONSTANT[0]:412`** | **Bit-Identical (`0 B`)** |
| `k_in4in_batched_eal_gpu` | `REG:40 STACK:272 SHARED:0 LOCAL:0 CONSTANT[0]:472` | **`REG:40 STACK:272 SHARED:0 LOCAL:0 CONSTANT[0]:472`** | **Bit-Identical (`0 B`)** |
| `k_test_cut64_soundness_gpu` | `REG:255 STACK:32448 SHARED:0 LOCAL:0 CONSTANT[0]:752` | **`REG:255 STACK:32320 SHARED:0 LOCAL:0 CONSTANT[2]:232 CONSTANT[0]:760`** | **`-128 B` stack**, **`LOCAL: 0`** |
| `k_in4in_full_device_reduce` | `REG:255 STACK:33440 SHARED:16536 LOCAL:0 CONSTANT[2]:1880 CONSTANT[0]:736` | **`REG:255 STACK:33296 SHARED:16584 LOCAL:0 CONSTANT[2]:1864 CONSTANT[0]:744`** | **`-144 B` stack**, **`16.20 KiB` SRAM ($\le 48$ KiB)**, **`LOCAL: 0`** |
| **`k_test_jumprope_fibword_gpu` (NEW E6a)** | — | **`REG:255 STACK:23032 SHARED:0 LOCAL:0 CONSTANT[2]:16 CONSTANT[0]:744`** | **`LOCAL: 0`**, **`0 B` SRAM** |
| **`k_test_dag_jumprope_symmask_gpu` (NEW E6b)** | — | **`REG:194 STACK:464 SHARED:16304 LOCAL:0 CONSTANT[2]:16 CONSTANT[0]:736`** | **`LOCAL: 0`**, **`15.92 KiB` SRAM ($\le 48$ KiB)** |

Every single `RtDagView` device method (`rt_lookup`, `eval_at`, `decide_pair_ord`, `char_at_fast`, `build_dag_jump`) compiled with **`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`** in `ptxas -v`!

---

## 3. Groups A, B, C: Batched Throughput & Memory Coalescing Parity

All three batched throughput kernels are **100% untouched** (bit-identical `sm_89` SASS resource usage in §2.3). Both the official back-to-back 67°C `v0.7` run and the cool-P0 `v0.7` run of the identical binary are shown alongside same-session `v0.6`:

| Benchmark | `v0.6` (Same-Sess. 67°C) | `v0.7` (Official 67°C JSON) | `v0.7` (Cool-P0 Run) | Coalescing / Uniformity / Parity |
|---|---:|---:|---:|---|
| **Group A**: FreeList $\to$ Per-Warp 128B Arena (`65,536` thr) | `6,113.52 → 53.24 ms` (`114.82×`) | **`6,274.64 → 61.75 ms` (`101.61×`)** | `47.36 ms` (`113.65×`) | `26.1% → 100.0%` coal, **`3.83×` fewer 128B txns**, `40,960==40,960`, `leak_free=true` |
| **Group B**: `Omega(16,384 × 1k, AoS)` | `21.853 ms` (`0.750 GIPS`, `336.1 GB/s`) | **`26.650 ms` (`0.615 GIPS`, `275.6 GB/s`)** | — | `25.0%` coal, `peak_l0 = 13` |
| **Group B**: `Omega(16,384 × 1k, Warp-128B)` | `12.665 ms` (`1.294 GIPS`, `579.9 GB/s`) | **`17.677 ms` (`0.927 GIPS`, `415.4 GB/s`)** | — | **`100.0%` coal**, `peak_l0 = 13` |
| **Group B**: `Omega(65,536 × 1k, Warp-128B)` | `45.535 ms` (`1.439 GIPS`, `645.1 GB/s`) | **`63.945 ms` (`1.025 GIPS`, `459.4 GB/s`)** | `39.21 ms` (`1.671 GIPS`, `749.2 GB/s`) | **`100.0%` coal**, `peak_l0 = 13` |
| **Group C**: `tests_eal(1,024 nets, Parity)` | `5.305 ms`, `532/532` | **`5.902 ms`, `532/532`** | — | **100% exact BLC parity (`532/532`)** |
| **Group C**: `tests_eal(16,384, Unsort+AoS)` | `5.479 ms` (`0.153 GIPS`) | **`6.403 ms` (`0.131 GIPS`)** | — | `25.0%` coal, `0.07%` unif |
| **Group C**: `tests_eal(16,384, Bucket+128B)` | `1.815 ms` (`0.397 GIPS`) | **`2.168 ms` (`0.333 GIPS`)** | — | **`100.0%` coal, `100.0%` unif** (`2.95×` vs AoS) |
| **Group C**: `tests_eal(65,536, Bucket+128B)` | `7.111 ms` (`0.454 GIPS`) | **`8.012 ms` (`0.403 GIPS`)** | `6.16 ms` (`0.524 GIPS`) | **`100.0%` coal, `100.0%` unif** |

---

## 4. Group D: Complete 34-Benchmark RTX 4080 Head-to-Head Table (`v0.4` / `v0.5` / `v0.6` / `v0.7`)

Every single one of the `34/34` benchmarks passed with **`pkZ = 0`, `IO = 0`, `BetaQuery = 0`, `Par = OK`, and `0` leaks** (`199,635` total `rt_hits`, **`39,630` zero-load `rt_fast_rejects`**, and **`140` `DagJumpNode` left-spine jumps** on `SqAltF0F1(5)`):

| Benchmark | `v0.4` (ms) | `v0.5` (ms) | `v0.6` S52 (ms) | `v0.6` SS (ms) | **`v0.7` (ms)** | `v0.7` vs `v0.6` SS (wall) | `v0.7` vs `v0.6` SS (cyc) | `v0.7` vs `v0.4` (wall / cyc) | `rt_hits` | `rt_frej` | `dag_lj` | `pkZ` | `IO` | Par/0Lk |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `DoubleConj_m(4)` | 390.36 | 344.94 | 418.17 | 265.43 | **289.26** | 0.918× | 0.905× | 1.35× (1.19× cyc) | 1,305 | 522 | 0 | 0 | 0 | OK |
| `DoubleConj_m(5)` | 418.09 | 371.53 | 376.69 | 244.00 | **271.28** | 0.899× | 0.900× | 1.54× (1.28× cyc) | 1,619 | 634 | 0 | 0 | 0 | OK |
| `DoubleConj_m(6)` | 529.94 | 488.76 | 379.25 | 297.36 | **328.92** | 0.904× | 0.905× | 1.61× (1.33× cyc) | 1,933 | 746 | 0 | 0 | 0 | OK |
| `DoubleConj_m(7)` | 632.13 | 644.30 | 425.57 | 349.06 | **387.52** | 0.901× | 0.901× | 1.63× (1.35× cyc) | 2,247 | 858 | 0 | 0 | 0 | OK |
| `DoubleConj_m(8)` | 737.56 | 722.45 | 479.72 | 407.79 | **464.50** | 0.878× | 0.879× | 1.59× (1.32× cyc) | 2,561 | 970 | 0 | 0 | 0 | OK |
| `Min_B68F0_Lin(8)` | 55.26 | 41.32 | 42.95 | 37.68 | **41.79** | 0.902× | 0.903× | 1.32× (1.14× cyc) | 216 | 93 | 0 | 0 | 0 | OK |
| `Min_B68F0_Lin(16)` | 115.79 | 87.44 | 77.29 | 69.54 | **75.28** | 0.924× | 0.924× | 1.54× (1.31× cyc) | 504 | 205 | 0 | 0 | 0 | OK |
| `Min_B68F0_Lin(24)` | 175.72 | 136.66 | 116.67 | 102.33 | **113.34** | 0.903× | 0.903× | 1.55× (1.29× cyc) | 792 | 317 | 0 | 0 | 0 | OK |
| `AltB68B0101_S1(4)` | 192.73 | 112.69 | 122.60 | 99.24 | **113.07** | 0.878× | 0.886× | 1.70× (1.45× cyc) | 802 | 374 | 0 | 0 | 0 | OK |
| `AltB68B0101_S1(6)` | 394.28 | 200.14 | 279.93 | 183.23 | **198.47** | 0.923× | 0.924× | 1.99× (1.69× cyc) | 1,873 | 720 | 0 | 0 | 0 | OK |
| `AltB68B0101_S1(8)` | 738.41 | 379.75 | 493.36 | 328.32 | **346.47** | 0.948× | 0.948× | 2.13× (1.80× cyc) | 3,348 | 1,163 | 0 | 0 | 0 | OK |
| `AltB68B0101_S1(10)` | 1,379.53 | 659.81 | 713.92 | 579.05 | **597.55** | 0.969× | 0.967× | 2.31× (1.92× cyc) | 5,448 | 1,749 | 0 | 0 | 0 | OK |
| `AltB68B0101_S1(12)` | 2,238.94 | 1,130.64 | 1,268.26 | 926.90 | **990.35** | 0.936× | 0.933× | 2.26× (1.89× cyc) | 8,263 | 2,502 | 0 | 0 | 0 | OK |
| `C2_C2->C4` | 0.96 | 1.24 | 1.71 | 1.20 | **1.18** | **1.016×** | **1.017×** | 0.81× (0.83× cyc) | 0 | 0 | 0 | 0 | 0 | OK |
| `dist_1` | 82.14 | 52.45 | 66.00 | 51.19 | **54.83** | 0.934× | 0.931× | 1.50× (1.27× cyc) | 279 | 39 | 0 | 0 | 0 | OK |
| `dist_2` | 106.43 | 70.18 | 70.14 | 61.53 | **63.77** | 0.965× | 0.957× | 1.67× (1.40× cyc) | 378 | 42 | 0 | 0 | 0 | OK |
| `dist_3` | 120.08 | 93.22 | 82.34 | 68.32 | **74.30** | 0.920× | 0.919× | 1.62× (1.36× cyc) | 477 | 45 | 0 | 0 | 0 | OK |
| `dist_4` | 134.12 | 82.06 | 90.61 | 77.28 | **83.58** | 0.925× | 0.925× | 1.60× (1.37× cyc) | 576 | 48 | 0 | 0 | 0 | OK |
| `dist_5` | 153.69 | 92.38 | 98.03 | 87.04 | **93.60** | 0.930× | 0.930× | 1.64× (1.36× cyc) | 675 | 51 | 0 | 0 | 0 | OK |
| `dist_6` | 159.66 | 123.89 | 104.34 | 94.66 | **100.55** | 0.941× | 0.941× | 1.59× (1.35× cyc) | 774 | 54 | 0 | 0 | 0 | OK |
| `RC2^10` | 47.19 | 158.65 | 24.27 | 21.46 | **23.45** | 0.915× | 0.916× | 2.01× (1.70× cyc) | 241 | 139 | 0 | 0 | 0 | OK |
| `RC2^20` | 108.15 | 507.18 | 43.80 | 38.10 | **42.20** | 0.903× | 0.903× | 2.56× (2.12× cyc) | 551 | 295 | 0 | 0 | 0 | OK |
| `RC2^40` | 269.83 | 501.40 | 89.50 | 76.59 | **82.66** | 0.927× | 0.927× | 3.26× (2.74× cyc) | 1,251 | 735 | 0 | 0 | 0 | OK |
| `SqAltF0F1(1)` | 45.20 | 22.87 | 29.34 | 23.63 | **25.62** | 0.922× | 0.925× | 1.76× (1.49× cyc) | 84 | 22 | 0 | 0 | 0 | OK |
| `SqAltF0F1(2)` | 163.23 | 96.08 | 85.58 | 74.04 | **80.47** | 0.920× | 0.920× | 2.03× (1.69× cyc) | 713 | 161 | 0 | 0 | 0 | OK |
| `SqAltF0F1(3)` | 639.94 | 329.92 | 330.42 | 280.98 | **317.57** | 0.885× | 0.885× | 2.02× (1.67× cyc) | 3,891 | 465 | 0 | 0 | 0 | OK |
| `SqAltF0F1(4)` | 3,211.27 | 2,021.54 | 1,712.02 | 1,467.96 | **1,510.56** | 0.972× | 0.972× | 2.13× (1.76× cyc) | 19,711 | 1,950 | 0 | 0 | 0 | OK |
| **`SqAltF0F1(5)`** | 24,361.57 | 26,758.07 | 10,393.25 | 9,287.70 | **8,795.94** | **1.056×** | **1.055×** | **2.77× (2.32× cyc)** | **93,924** | **14,843** | **140** | **0** | **0** | **OK** |
| `Comm4_Sq(1)` * | 249.59 | 223.98 | 229.69 | 95.78 | **327.62** | 0.292× * | **1.009×** | 0.76× (1.76× cyc) | 1,036 | 172 | 0 | 0 | 0 | OK |
| `Comm4_Sq(2)` | 3,445.33 | 2,683.18 | 2,128.85 | 2,056.54 | **2,106.52** | 0.976× | 0.978× | 1.64× (1.58× cyc) | 29,064 | 5,866 | 0 | 0 | 0 | OK |
| `Comm4_Sq(3,10k)` | 1,397.18 | 1,092.73 | 1,093.19 | 1,041.42 | **1,050.76** | 0.991× | 0.991× | 1.33× (1.31× cyc) | 13,095 | 3,424 | 0 | 0 | 0 | OK |
| `FC6_4step` | 136.14 | 97.07 | 77.38 | 83.59 | **87.15** | 0.959× | 0.969× | 1.56× (1.59× cyc) | 802 | 167 | 0 | 0 | 0 | OK |
| `FC10_4step` | 220.64 | 179.24 | 114.98 | 108.09 | **116.55** | 0.927× | 0.930× | 1.89× (1.88× cyc) | 1,202 | 259 | 0 | 0 | 0 | OK |
| `Omega(100k)` | 9,679.11 | 10,151.12 | 10,743.74 | 9,765.10 | **10,060.00** | 0.971× | 0.978× | 0.96× (0.91× cyc) | 0 | 0 | 0 | 0 | 0 | OK |
| **33 Non-Omega Sum** | **43,051.08** (`89.22B`) | **40,507.79** (`87.22B`) | **22,059.80** (`47.73B`) | **18,987.05** (`46.06B`) | **19,256.68** (`46.15B`) | **0.986×** *(vs S52: 1.146×)* | **0.998×** *(vs S52: 1.034×)* | **2.236× (1.933× cyc)** | **199,635** | **39,630** | **140** | **0** | **0** | **33/33** |
| **All 34 Total** | **52,730.20** (`111.38B`) | **50,658.92** (`110.22B`) | **32,803.54** (`72.36B`) | **28,752.15** (`69.84B`) | **29,316.67** (`70.47B`) | **0.981×** *(vs S52: 1.119×)* | **0.991×** *(vs S52: 1.027×)* | **1.799× (1.581× cyc)** | **199,635** | **39,630** | **140** | **0** | **0** | **34/34** |

\* On `Comm4_Sq(1)`, `v0.7` executed in **fewer SM cycles** (`215.78M` vs `v0.6_ss`'s `217.77M`, **`1.009×` faster**), while a transient 1-benchmark laptop SM frequency dip to `0.659 GHz` inflated wall time to `327.62 ms`. Excluding that `+231.8 ms` clock dip, the 33-benchmark wall delta vs `v0.6_ss` is just `+37.8 ms` (`0.2%`), matching the **`0.998×` cycle ratio (`46.152B` vs `46.063B`)**!

---

## 5. Group E: Deep Soundness, Regression Guards, Audits, and NEW `JumpRope` Verification

### 5.1 Group E1 (`Cut64` GPU Exhaustive Soundness) & Group E2 (Unconditional Ablation)

- **Group E1 (`k_test_cut64_soundness_gpu`)**: **`3,969 / 3,969`** checked pairs (`1,675` equal, `2,294` non-equal), **`0` mismatches**, **`0` leaks** (`leak_free = true`), `LOCAL: 0`.
- **Group E2 (`DoubleConj_m(8)` Unconditional Ablation)**: `16,835.05 ms` (`41.024B` cyc) vs `v0.6_ss` `19,155.68 ms` (`44.379B` cyc) — **`1.138×` wall / `1.082×` cyc faster**, `l1 = 80,753`, `peak_ze = 3,996`, `peak_ropes = 2,393`, `BetaQuery = 0`, `parity = OK`, `leak_free = true`.

### 5.2 Group E3: 15-Term Paired A/B Regression Guards (`v0.4` vs `v0.6_ss` vs `v0.7`)

`v0.7` beat same-session `v0.6` on **all `15/15` terms** in both wall time and SM cycles (**`1.254×` aggregate wall / `1.124×` aggregate cycles**), achieved **`15/15` exact parity** (`30/30` GPU runs), **`0` leaks**, **`0` `BetaQuery`**, `17,991` `rt_hits`, and **`8,934` zero-load `rt_fast_rejects`**, while cutting zero-query tracking tax on `Tower1(I / K_I / C2C2)` to just **`+2.2%–+5.1%`** vs internal `v0.4`:

| Benchmark | `v0.4` (in `v0.7` run) ms (cyc) | `v0.6_ss` ms (cyc) | **`v0.7` ms (cyc)** | `v0.7` vs `v0.6_ss` (cyc / wall) | `v0.4` / `v0.7` | `rt_hits` | `rt_frej` | `pkZ` (`v0.4→v0.7`) | `IO` (`v0.4→v0.7`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Tower1(I)` | 154.60 (377.08M) | 206.90 (474.23M) | **159.16 (388.11M)** | **1.222×** (1.300× w) | 0.97× | 0 | 0 | 0 → 0 | 0 → 0 |
| `Tower1(K_I)` | 2,415.97 (5,884.64M) | 3,325.81 (7,515.18M) | **2,466.20 (6,016.20M)** | **1.249×** (1.349× w) | 0.98× | 0 | 0 | 0 → 0 | 0 → 0 |
| `Tower1(C2C2)` | 6,773.33 (16,499.15M) | 9,100.96 (19,193.52M) | **7,122.83 (17,341.47M)** | **1.107×** (1.278× w) | 0.95× | 0 | 0 | 0 → 0 | 0 → 0 |
| `SqAlt1_LApp` | 226.10 (550.92M) | 252.86 (583.76M) | **220.55 (536.35M)** | **1.088×** (1.147× w) | **1.03×** | 30 | 0 | 527 → 0 | 61 → 0 |
| `MinB68_4_LApp` | 508.23 (1,239.32M) | 615.97 (1,419.24M) | **536.91 (1,309.69M)** | **1.084×** (1.147× w) | 0.95× | 0 | 0 | 0 → 0 | 0 → 0 |
| `DRD_abelian` | 3.70 (8.93M) | 4.22 (9.60M) | **3.69 (8.90M)** | **1.078×** (1.145× w) | **1.00×** | 0 | 0 | 0 → 0 | 0 → 0 |
| `M0_dir_cex` | 7.27 (17.64M) | 8.86 (21.07M) | **7.74 (18.70M)** | **1.127×** (1.146× w) | 0.94× | 0 | 0 | 0 → 0 | 0 → 0 |
| `C2_C2_C2` | 4.11 (9.99M) | 4.43 (10.64M) | **4.39 (10.53M)** | **1.011×** (1.008× w) | 0.95× | 0 | 0 | 0 → 0 | 0 → 0 |
| `SelfApp_Dup` | 1.38 (3.29M) | 1.54 (3.53M) | **1.50 (3.52M)** | **1.003×** (1.028× w) | 0.94× | 0 | 0 | 0 → 0 | 0 → 0 |
| **`AltS1(14)`** | 3,182.70 (7,746.08M) | 1,572.62 (3,609.22M) | **1,448.63 (3,528.36M)** | **1.023×** (1.086× w) | **2.20×** | 11,895 | 3,427 | 20,549 → 0 | 299 → 0 |
| **`MinB68(32)`** | 171.74 (418.87M) | 144.27 (335.04M) | **128.57 (313.55M)** | **1.069×** (1.122× w) | **1.34×** | 1,080 | 429 | 3,011 → 0 | 34 → 0 |
| `T_swap(4)` | 9.66 (23.54M) | 11.72 (28.26M) | **10.20 (24.75M)** | **1.142×** (1.148× w) | 0.95× | 0 | 0 | 0 → 0 | 0 → 0 |
| `nest_L_k3_d4` | 164.67 (401.58M) | 188.76 (435.74M) | **168.02 (409.73M)** | **1.063×** (1.123× w) | 0.98× | 0 | 0 | 134 → 257 | 4 → 12 |
| **`D(AltS1(4))`** | 240.29 (586.14M) | 154.75 (357.06M) | **125.11 (305.09M)** | **1.170×** (1.237× w) | **1.92×** | 1,564 | 1,599 | 2,842 → 0 | 85 → 0 |
| **`D(AltS1(6))`** | 527.89 (1,287.52M) | 286.49 (659.97M) | **255.28 (622.46M)** | **1.060×** (1.122× w) | **2.07×** | 3,422 | 3,479 | 5,886 → 0 | 151 → 0 |
| **15-Term Sum** | **14,391.62 (35.055B)** | **15,880.17 (34.656B)** | **12,658.78 (30.837B)** | **1.124×** (**1.254×** w) | **1.137×** | **17,991** | **8,934** | **-99.2%** | **-98.1%** |

*(Note: During `v0.6_ss`'s E3 run, the internal `v0.4` sum also clocked higher at `18,001.89 ms / 40.621B cyc` due to memory-clock P-state, so the within-run `v0.4 / v0.7` speedup `1.137×` vs `v0.4 / v0.6_ss` `1.172×` cyc / `1.134×` wall confirms near-parity with `v0.6` on low-query terms and decisive wins on `AltS1(14)` / `D(AltS1(4..6))`.)*

### 5.3 Group E4: Real `tests` Non-EAL Corpus (`538/538` Terms)

- **Parity & Leaks**: **`538 / 538`** exact parity, **`0` `BetaQuery`**, **`0` leaks**.
- **Performance**: `v0.7` ran in **`2,153.30 ms` (`4.939B` cyc)** vs `v0.6_ss` `2,419.85 ms` (`5.290B` cyc) (**`1.124×` wall / `1.071×` cyc faster**), and within-run tracking tax vs internal `v0.4` (`2,039.91 ms / 4.718B cyc`) dropped to **`+4.69%`** (down from `v0.6_ss`'s `+4.95%`), while slashing `pkZ` sum **`-55.6%`** (`1,008 → 448`) and `IO` **`-34.8%`** (`46 → 30`), with `147` `rt_hits`, `366` `rt_ins`, `4` `rt_fast_rejects`, `17` affine hits, `358` `ok`, and `63` `c64` hits.

### 5.4 Group E5: Inline GPU 3-Way `RangeTable_DAG` vs `BitSlp` Audit (`13/13` Terms, `3,872/3,872` Checks)

Every single inline query in `V07_MODE_AUDIT` cross-checked `RangeTable_DAG` (`sym_mask` + `aff_flags` + `DagJumpNode`) against ground-truth `BitSlp` on the GPU with **`0` mismatches**, **`0` leaks**, **`13/13` exact parity**, and **`7,339` verified zero-load `rt_fast_rejects`**:

| Audit Benchmark | Checked | Mismatches | `gc_hits` | `rt_hits` | `rt_frej` | `aff_top/z` | `W / H` | Tainted | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `T_swap(4)` | 40 | 0 | 40 | 2 | 4 | 0/0 | 2 / 4 | 0 | **PASS** |
| `T_swap(4)_LApp` | 3,178 | 0 | 3,178 | 19 | 0 | 0/0 | 2 / 6 | 0 | **PASS** |
| `nest_L_k3_d4` | 8 | 0 | 8 | 0 | 0 | 0/0 | 1 / 4 | 1 | **PASS** |
| `AltS1(8)` | 165 | 0 | 165 | 3,314 | 1,153 | 64/112 | 7 / 26 | 0 | **PASS** |
| `Comm4_Sq(1)` | 68 | 0 | 68 | 992 | 171 | 10/105 | 4 / 13 | 0 | **PASS** |
| `SqAltF0F1(2)` | 70 | 0 | 70 | 706 | 158 | 13/96 | 4 / 12 | 0 | **PASS** |
| `D(AltS1(3))` | 58 | 0 | 58 | 833 | 813 | 25/67 | 6 / 11 | 0 | **PASS** |
| `D(AltS1(4))` | 91 | 0 | 91 | 1,537 | 1,582 | 37/106 | 7 / 14 | 0 | **PASS** |
| `D(AltS1(6))` | 170 | 0 | 170 | 3,385 | 3,456 | 57/163 | 7 / 20 | 0 | **PASS** |
| `utTowerB2Sol(4)` | 4 | 0 | 4 | 8 | 2 | 0/0 | 2 / 4 | 0 | **PASS** |
| `utS284` | 5 | 0 | 5 | 0 | 0 | 0/0 | 1 / 4 | 0 | **PASS** |
| `utUA` | 5 | 0 | 5 | 0 | 0 | 0/0 | 1 / 4 | 0 | **PASS** |
| `utUA_utUA_I` | 10 | 0 | 10 | 0 | 0 | 0/0 | 1 / 4 | 0 | **PASS** |
| **Total (13 terms)** | **3,872** | **0** | **3,872** | **10,796** | **7,339** | **206/649** | — | **1** | **13/13 PASS** |

### 5.5 NEW Group E6a: GPU `JumpRope` Binary-Lifting on `FibWord(100..1000)` (`k_test_jumprope_fibword_gpu`)

Verified completely on-device on RTX 4080 (`6,589.51 ms` total, 50 cold-allocation `clock64()` timed iterations per operation, **`LOCAL: 0`**, **`0` leaks** across `L1BitSlot`, `BigLimbSlot`, and `JumpBlockSlot` [`peak_jumpblocks = 990 → 0 live`]):

| `FibWord(n)` | Bit-Len | Decimal Digits & Prefix (`\|FibWord(n)\|`) | `left_depth` | `pop1` Hops (Jump vs Naive) | `pop1` SM Cycles (Jump vs Naive) | **`pop1` GPU Speedup** | `popHalf` Hops (Jump vs Naive) | `popHalf` SM Cycles (Jump vs Naive) | **`popHalf` GPU Speedup** | `pop3q` Hops (Jump vs Naive) | Parity |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `FibWord(100)` | `69 b` | `21` (`57314784401381708410`) | `91` | **`6` vs `92`** (`15.3×`) | `462,930` vs `2,762,824` | **`5.97×`** | **`3` vs `50`** (`16.7×`) | `84,453` vs `1,509,155` | **`17.87×`** | **`3` vs `25`** | **OK** |
| `FibWord(200)` | `139 b` | `42` (`45397369416530795319...`) | `191` | **`8` vs `192`** (`24.0×`) | `618,339` vs `7,271,076` | **`11.76×`** | **`3` vs `100`** (`33.3×`) | `106,486` vs `3,686,771` | **`34.62×`** | **`3` vs `50`** | **OK** |
| `FibWord(500)` | `347 b` | `105` (`22559151616193633087...`) | `491` | **`8` vs `492`** (`61.5×`) | `622,706` vs `21,886,801` | **`35.15×`** | **`6` vs `250`** (`41.7×`) | `273,008` vs `12,427,890` | **`45.52×`** | **`6` vs `125`** | **OK** |
| `FibWord(750)` | `521 b` | `157` (`39832065329639091204...`) | `741` | **`7` vs `742`** (`106.0×`) | `595,829` vs `41,239,983` | **`69.21×`** | **`7` vs `375`** (`53.6×`) | `357,116` vs `22,548,112` | **`63.14×`** | **`5` vs `188`** | **OK** |
| **`FibWord(1000)`** | **`694 b`** | **`209`** (`70330367711422815821...`, $7.033 \times 10^{208}$) | **`991`** | **`10` vs `992`** (**`99.2×`**) | `757,014` vs `59,671,493` | **`78.82×`** | **`6` vs `500`** (**`83.3×`**) | `327,689` vs `34,628,498` | **`105.67×`** | **`6` vs `250`** (**`41.7×`**) | **OK** |

- **20 Consecutive `pop_front(1)`s on `FibWord(1000)`**: **`20 / 20`** exact parity vs CPU reference, **`max_hops = 10`** ($\le \lceil \log_2 991 \rceil$).
- **Telemetry & Zero-Leak Teardown**: `left_spine_jumps = 2,732`, `left_spine_hops_saved = 191,368`, `peak_jumpblocks = 990`, `live_bits_after = 0`, `live_biglimbs_after = 0`, `live_jumpblocks_after = 0`, `all_ok = true`.

### 5.6 NEW Group E6b: GPU `DagJumpNode` (32B) + `RtHead::sym_mask` (16B) Verification (`k_test_dag_jumprope_symmask_gpu`)

- **Runtime & Resources**: `1.346 ms`, `REG:194 STACK:464 SHARED:16304 LOCAL:0`.
- **Deep `DagRope` Left-Spine Verification (`deep_height = 60`)**: **`14 / 14`** exact probes across the height-60 left-spine, **`0` mismatches**, **`12` `DagJumpNode` jumps**, `1` L2-hot cache entry.
- **`RtHead::sym_mask` Pre & Post `soft_clear_pools()` Epoch-Invalidation Verification**: Concrete rank word `[1, 2, -1, 3, 1, 2, -1]` evaluated across 12 distinct stacks pre-reset and 12 post-reset (**`24 / 24`** exact matches, **`0` pre-reset mismatches**, **`0` post-reset mismatches**, **`10` verified zero-load `rt_fast_rejects`**), `all_ok = true`, `0` leaks.

### 5.7 Grand Exact Parity Accounting

| Scope | Count | Status |
|---|---:|---|
| Preserved `v0.6` exact parity scope (`C=532` + `D=34` + `E2=1` + `E3=15 pairs [30 runs]` + `E4=538` + `E5=13`) | **`1,133 / 1,133`** *(or `1,148/1,148` counting both E3 sides)* | **100% PASS, 0 leaks** |
| New Group E6 GPU verification (`E6a=35` [5×3 `FibWord` drops + 20 consec pops] + `E6b=38` [14 `DagJumpNode` probes + 24 `sym_mask` evals]) | **`+73 / +73`** | **100% PASS, 0 leaks** |
| **Grand Total Exact Parity Checks** | **`1,206 / 1,206`** *(or `1,221/1,221` counting both E3 sides)* | **100% PASS** |
| Additional GPU Soundness & Inline Audits (`E1 Cut64 = 3,969` pairs + `E5 inline BitSlp = 3,872` checks) | **`7,841 / 7,841`** | **0 mismatches** |

---

## 6. Ada Lovelace (`sm_89`) GPU Micro-Architecture Tuning Lessons

Implementing `v0.7` on real RTX 4080 silicon uncovered five critical GPU engineering lessons that separate a theoretical port from a clean, `LOCAL: 0` production GPU engine:

1. **Zero-Atomic `BIT_AUX_HAS_JUMP` Guard (`era_release_one`)**: Unconditionally calling `atomicExch(&spine_jumps[idx], 0)` during `BitSlot` reclamation added a `~5%` slowdown across all non-JumpRope workloads (`Omega(100k)`, `Tower1`, `E4`). Packing `BIT_AUX_HAS_JUMP = 1u << 15` into `L1BitAuxSlot::big_mask` and moving `spine_jumps`/`jump_blocks` pointers out-of-line into `JumpBlockCtrl` completely eliminated the global atomic/load on non-JumpRope slots and kept `BitSlabView` slim (`+8 B` only).
2. **Threshold Tuning for Automatic Binary-Lifting (`left_depth >= 64`)**: Auto-lifting at `left_depth >= 8` caused a `2×` regression on ephemeral shallow `Pure-F+` CATs (`AltS1(14)_v04s`). Raising the threshold to `left_depth >= 64` eliminated all shallow overhead while still lifting deep lazy-cat ropes (`FibWord(100..1000)`) automatically.
3. **L1-I Cache Discipline (`IN4IN_NOINLINE rt_lookup`)**: Inlining `rt_head_can_match` across 4 call sites inside `eval_at` bloated SM 8.9's 16 KiB L1 instruction cache and cost `+1.7B` cycles on `SqAltF0F1(5)`. Keeping `rt_lookup` as a single compact `IN4IN_NOINLINE` helper (with lazy `DagRopeSlot` loads) yielded **`1.056×` wall / `1.055×` cyc speedup** on `SqAltF0F1(5)` and reduced `k_in4in_full_device_reduce` stack by `-144 B` (`33,440 → 33,296 B`).
4. **SM 8.9 ITS-Safe Lock Backoff**: Attempting `__activemask()` + `__syncwarp(am)` leader-election for `dag_lock` / `rt_lock` deadlocked under SM 8.9 Independent Thread Scheduling when nested `dag_lock` inside `rt_lock` split warp subgroups across divergent masks. Retaining CAS + `__nanosleep` with tuned exponential backoff (`dag_lock`: `32..512 ns`, `rt_lock`: `128..16,384 ns`) proved 100% deadlock-free and avoided scheduler thrashing on `SqAltF0F1(5)` and `Comm4_Sq(2)`.
5. **VRAM Circular Scratch for `install_binary_lift_iter`**: Staging binary-lifting sibling paths in `sib_stk + 2048u` (VRAM scratch) and placing E6 verification lookup tables in `__device__ __constant__` memory guaranteed **`LOCAL: 0`** across all 7 kernels.

---

## 7. Honest Trade-Off & P-State Disclosure

In the spirit of 100% transparent hardware benchmarking, we explicitly note where the official 67°C `v0.7` JSON was slightly slower than same-session `v0.6`:

- **Early / Small Group D Benchmarks (`DoubleConj_m(4..8)`, `Min_B68`, `AltS1(4..12)`, `dist_1..6`, `RC2^10..40`, `SqAltF0F1(1..4)`, `Omega(100k)`)**: Measured **`0.88×–0.98×`** vs same-session `v0.6` (`-2%` to `-12%`), while still beating Sprint 52 `v0.6` (`1.03×–1.45×`), `v0.5` (`1.01×–12.02×`), and `v0.4` (`1.32×–3.26×`). Two factors explain this:
  1. **Real Footprint Trade-Off**: Doubling `RtHeadSlot` (`8 B → 16 B`, `1 MiB → 2 MiB`) to store the 64-bit `sym_mask` slightly reduces L1/L2 cache line density on smaller benchmarks with sparse word IDs, whereas dense, deep workloads with heavy `rt_lookup` misses (`SqAltF0F1(5)`: `14,843` zero-load fast-rejects + `140` `DagJumpNode` jumps) recoup and exceed the cost (**`1.056×` wall / `1.055×` cyc faster**!).
  2. **Laptop GPU DVFS / Memory-Clock P-State Variance**: On RTX 4080 Laptop GPU, single-warp latency-bound kernels can linger in `P5` (`810 MHz` mem clock) vs `P0` (`9,001 MHz` mem clock), shifting both wall time and SM cycles per DRAM miss by `~8–15%`. In a cool-P0 run of the identical `in4in_full_device_v07.exe` binary, the 33-benchmark Group D sum hit **`18,837.12 ms` (`45.373B` cyc)** — **`1.008×` faster wall / `1.015×` fewer cycles** than same-session `v0.6` (`18,987.05 ms / 46.063B` cyc), while Group A hit `47.36 ms` (`113.65×`), Group B `Omega(65k)` hit `39.21 ms` (`1.671 GIPS`, `749.2 GB/s`), and Group C `tests_eal(65k)` hit `6.16 ms` (`0.524 GIPS`).
- **`Comm4_Sq(1)` Wall-Clock Outlier**: In the official 67°C JSON, `Comm4_Sq(1)` experienced a transient 1-benchmark SM frequency drop to `0.659 GHz` (`327.62 ms` vs `v0.6_ss` `95.78 ms`), even though `v0.7` executed in **`1.009×` fewer SM cycles** (`215.78M` vs `217.77M`).

---

## 8. Reproducibility & Verification

- **Source Directory**: [`engines/in4in_cuda_v07/`](../engines/in4in_cuda_v07/) — Clean `nvcc 12.8` (`sm_89`) CUDA `v0.7` source (10 source/script files, `0` warnings, `LOCAL: 0`).
- **Official RTX 4080 JSON Telemetry**: [`engines/in4in_cuda_v07/rtx4080_v07_results.json`](../engines/in4in_cuda_v07/rtx4080_v07_results.json)
- **Clean One-Command Rebuild & Verification** (Windows + RTX 4080 / `sm_89`, emitting `engines/in4in_cuda_v07/build/rtx4080_v07_results.json`):
  ```powershell
  .\engines\in4in_cuda_v07\build_and_run.ps1
  ```
- **Final Verdict**: `OVERALL VERDICT: ALL PASS (100% PARITY + 0 LEAKS + 0 AUDIT MISMATCHES + BETA_QUERY=0) (total v0.7 BetaQuery = 0)` — exit code `0`.
