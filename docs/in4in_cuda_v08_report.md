# Candidate 101 (`s8s10-cdd101`) — Sprint 56 Track 56F: `in4in_cuda_v08` (Unconditional `54A` `O(1)` Origin Fast-Reject + `8B` Packed `RtHead` + Zero-`BitSlp` `RangeTable_DAG`) Real RTX 4080 Benchmark Report

**Date**: 2026-12-24  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, SM 8.9, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v08/`](../engines/in4in_cuda_v08/)  
**Official `v0.8` Telemetry JSON**: [`engines/in4in_cuda_v08/rtx4080_v08_results.json`](../engines/in4in_cuda_v08/rtx4080_v08_results.json)  
**Same-Session Unmodified `v0.7` Baseline Reference**: Unmodified [`engines/in4in_cuda_v07/`](../engines/in4in_cuda_v07/) compiled in an isolated build directory and run back-to-back in the same RTX 4080 session (starting at `64°C`)  
**Historical `v0.3` / `v0.4` / `v0.5` / `v0.6` / `v0.7` References**: [`engines/in4in_cuda_v07/rtx4080_v07_results.json`](../engines/in4in_cuda_v07/rtx4080_v07_results.json), [`engines/in4in_cuda_v06/rtx4080_v06_results.json`](../engines/in4in_cuda_v06/rtx4080_v06_results.json), [`docs/in4in_cuda_v07_report.md`](./in4in_cuda_v07_report.md), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary

`in4in_cuda_v08` evolves the full-device, zero-host-roundtrip NVIDIA CUDA GPU engine (`in4in_cuda_v07` $\to$ `in4in_cuda_v08`) by porting all three theory-powered breakthroughs proven in `in4in_gpu_slab_rs v0.8.5` (`55F`) onto real Ada Lovelace (`sm_89`) GPU warps and L2 cache — while keeping **all 11 core ABI POD structs 100% bit-for-bit unchanged**, **`LOCAL: 0` across all 7/7 device kernels**, **`0` compiler warnings**, **`BetaQuery = 0`**, and **`0` memory leaks**:

1. **Unconditional `54A`/`55A` `O(1)` Origin Fast-Reject (`theorem_fastReject_runOpSched_unconditional`) in Compact Parallel `d_l0_origins` (`0 B` Added to `L0Slot` / `L0BkSlot`!)** ([`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v08/in4in_l0_kernel.cuh), [`in4in_cpu_ref.hpp`](../engines/in4in_cuda_v08/in4in_cpu_ref.hpp)):
   - Tracks `uint32_t origin` in a compact parallel `d_l0_origins` array indexed by `L0` slot (only read/written on `TAG_DUP_POS`/`TAG_DUP_NEG`, with wrap-safe `next_orig_id` assignment during compilation and conservative `0`-sentinel fallback), adding **zero bytes** to `L0Slot(32B)` or `L0BkSlot(32B)`.
   - On every `DupPos >< DupNeg` active pair, `oa != 0 && ob != 0 && oa != ob` fires `COMM` immediately in **1 GPU register compare** (`O(1)` — zero `RangeTable_DAG` lookup, zero Layer-1 dispatch, zero `BitSlp` allocation!).
   - Achieves **`100.00%` (`4,496 / 4,496`)** `orig_fast_comm` hit rate across ALL 33 non-Omega Group D benchmarks, **`94.96%` (`358 / 377`)** on the real `tests` (`538/538`) corpus, **`94.44%` (`51 / 54`)** on `SqAlt1_LApp`, and **`91.18%` (`33,289 / 36,509`)** across Group E3!
   - **NEW Group E7 GPU 3-Way `orig_fast_comm` & `dup_ann` Exact `BitSlp` Oracle Audit** (`V08_FLAG_AUDIT_ORIG_COMM`): Audits **every** `orig_fast_comm` (asserting exact 3-way `BitSlp` order $\neq 0$) and **every** `dup_ann` (asserting `!(oa != 0 && ob != 0 && oa != ob)`) directly on GPU across **13 titans/witnesses** (including `D(D)_2k`, `RC2^40`, `DoubleConj(8)`, `AltS1(12)`, `SqAltF0F1(4/5)`, `Comm4_Sq(2/3)`, `D(AltS1(6))`, `SqAlt1_LApp`) plus the entire **`538 / 538` `tests` corpus**: **`19,302 / 19,302` audited GPU events, `0` mismatches, `0` leaks, `BetaQuery = 0`**!
2. **Pack `RtHeadSlot` Back `16 B` $\to$ `8 B` (`-50%` `rt_heads` L2 Footprint: `2.0 MiB` $\to$ `1.0 MiB`)** ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v08/in4in_rangetable_device.cuh#L670-L786)):
   - Packs `{epoch:12 | head20:20 | sym_mask32:32}` into a single `uint64_t` loaded via one 64-bit `LDG.E.64` (`gc_ld_ca_u64`), enforced by `static_assert(sizeof(RtHeadSlot) == 8)`.
   - Halves `rt_heads` memory footprint for **2× L2 cache-line density** while retaining full zero-load `sym_mask32` fast-reject (`39,567` Group D fast-rejects, `14,868` on `SqAltF0F1(5)` alone, and `32`-symbol bitset with overflow bit 31).
   - **100% recovers AND surpasses `v0.6` on small/medium Group D benchmarks**: on the 32 non-Omega benchmarks excluding `SqAltF0F1(5)` (where `v0.7`'s `16B` `RtHead` had regressed `-5.2%` vs `v0.6`), `v0.8` hits **`8,904.52 ms` / `20.842B` cycles** — **`1.080×` wall / `1.087×` cycles faster than same-session `v0.7`** and **`1.089×` wall / `1.125×` cycles faster than `v0.6`**!
3. **Zero-`BitSlp` `RangeTable_DAG` (`skip_eager_bp_in_rt_dag`) + Zero-Atomic `era_release_rope_one` Fast-Path** ([`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v08/in4in_l0_kernel.cuh), [`in4in_l1_device.cuh`](../engines/in4in_cuda_v08/in4in_l1_device.cuh)):
   - Skips eager `base_pt` / `BitSlp` construction whenever `RangeTable_DAG` is active (falling back seamlessly on saturation/taint, as proven on `nest_L_k3_d4` and tainted `tests` cases), and guards `shortcut_idx` / `base_pt_idx` / `memo_head` in `era_release_rope_one` with relaxed loads before `ATOM.E.EXCH` (eliminating **3 global atomics per rope free** when `0`, which is 100% of zero-`BitSlp` ropes!).
   - Drops **`peak_bits = 0`** (down from `722` in `v0.7` and `91,044` in `v0.4`), **`peak_bp = 0`** (down from `2,062` in `v0.7` and `8,128` in `v0.4`), and **`peak_ze = 0`** across **ALL `34 / 34` Group D benchmarks**!

### Headline RTX 4080 Results (`v0.4` / `v0.6` / `v0.7` Same-Session / `v0.8` Final)

> **Thermal & P-State Disclosure**: Both the same-session unmodified `v0.7` baseline (starting at `64°C` → `75°C`, Group D SM boost `~2,430 MHz`) and [`engines/in4in_cuda_v08/rtx4080_v08_results.json`](../engines/in4in_cuda_v08/rtx4080_v08_results.json) (final `v0.8` binary, starting at `55°C` → `70°C`, Group D SM boost `~2,445 MHz`) were run back-to-back in the same RTX 4080 session. Both **wall time (`ms`)** and **clock-independent SM cycles (`clock64()`)** are reported everywhere.

| Metric | `v0.4` (Sprint 52) | `v0.6` (Sprint 54) | `v0.7` (Same-Sess. S56) | **`v0.8` (Final S56)** | `v0.8` vs `v0.7_ss` (`vs v0.4`) |
|---|---:|---:|---:|---:|---:|
| **Total `BetaQuery` across entire suite** | `0` | `0` | `0` | **`0` (every run)** | **`0` (`100%` Beta-free)** |
| **Verified Exact Parity / Oracle Audit Proof** | `1,115/1,115` | `1,133/1,133` + `3,969` E1 + `3,872` E5 | `1,206/1,206` + `3,969` E1 + `3,872` E5 | **`1,757/1,757`** *(1,206 + 551 E7)* + **`3,969` E1** + **`3,979` E5** + **`19,302` E7** | **`100%` Parity, `0` Leaks, `0` Mismatches** |
| **Group D `pkB = 0` & `pkBP = 0` & `pkZ = 0` & `IO = 0`** | `pkB=91,044`, `pkBP=8,128`, `pkZ=532,723` | `pkB=732`, `pkBP=2,055`, `pkZ=0` | `pkB=722`, `pkBP=2,062`, `pkZ=0` | **`34/34` ALL ZERO (`pkB=0, pkBP=0, pkZ=0, IO=0`)!** | **100% Zero-`BitSlp` Group D!!** |
| **Flagship `SqAltF0F1(5)` ms / Cyc / L1 / `pkB`** | `24,361.57 ms` (`49.75B`) / `4.59M` / `37,400+` | `9,287.70 ms` (`22.62B`) / `364,787` / `43` | `8,879.47 ms` (`21.58B`) / `364,458` / `43` | **`8,062.43 ms` (`19.76B`) / `359,345` / `0`** | **`1.101×` w / `1.092×` c (`3.02×` w / `2.52×` c)** |
| **33 Non-Omega Group D Sum (incl. `SqAlt5`)** | `43,051.08 ms` (`89.22B`) / `7.43M` L1 | `18,987.05 ms` (`46.06B`) / `1.28M` L1 | `18,498.66 ms` (`44.23B`) / `1.28M` L1 | **`16,966.95 ms` (`40.60B`) / `1.20M` L1 / `0` Bit** | **`1.090×` w / `1.089×` c (`2.54×` w / `2.20×` c)** |
| **32 Non-Omega Group D Sum (excl. `SqAlt5`)** | `18,689.51 ms` (`39.47B`) / `2.84M` L1 | `9,699.35 ms` (`23.45B`) / `918k` L1 | `9,619.19 ms` (`22.65B`) / `918k` L1 | **`8,904.52 ms` (`20.84B`) / `842k` L1 / `0` Bit** | **`1.080×` w / `1.087×` c (`1.125×` c vs `v0.6`!)** |
| **`Omega(100k)` (`100k` commits)** | `9,679.11 ms` (`22.16B`) | `9,765.10 ms` (`23.78B`) | `10,141.69 ms` (`24.71B`) | **`7,969.16 ms` (`19.48B`) / `0` Bit** | **`1.273×` w / `1.268×` c (`-5.23B` cyc!)** |
| **All 34 Group D Total (incl. `Omega(100k)`)** | `52,730.20 ms` (`111.38B`) / `8.40M` L1 | `28,752.15 ms` (`69.84B`) / `2.25M` L1 | `28,640.35 ms` (`68.94B`) / `2.25M` L1 | **`24,936.11 ms` (`60.08B`) / `2.17M` L1 / `0` Bit** | **`1.149×` w / `1.147×` c (`34/34` cyc wins!!)** |
| **E3 12 Non-`Tower1` Extra A/B Aggregate** | `4,876.95 ms` (`11.61B`) *(internal `v0.4`)* | — | `2,857.85 ms` (`6.96B`) | **`2,741.05 ms` (`6.70B`)** (`11/12` cyc wins!) | **`1.043×` w / `1.040×` c (`1.73×` c vs `v0.4`)** |
| **E3 All 15 Extra A/B Aggregate (incl. 3 `Tower1`)** | `13,862.57 ms` (`33.58B`) *(internal `v0.4`)* | `15,880.17 ms` (`34.66B`) | `12,521.78 ms` (`30.50B`) | **`13,966.34 ms` (`34.14B`)** *(Tower1 `pkB: 818→0`)* | **`0.897×` w / `0.893×` c** *(honest trade-off, §5)* |
| **E4 Real `tests` Corpus (`538/538` terms)** | `2,234.49 ms` (`4.46B`) *(internal `v0.4`)* | `2,419.85 ms` (`5.29B`) | `2,149.71 ms` (`5.03B`) / `302k` L1 | **`2,326.36 ms` (`4.60B`) / `292k` L1 / `94.96%` oFC** | **`1.093×` SM cycles (`-429M` cyc!)** *(DVFS wall note §5)* |
| **E6a `JumpRope` `FibWord(1000)` ($7.03 \times 10^{208}$)** | `992` hops *(naive)* | `992` hops *(naive)* | `10` / `6` hops (`78.8×`/`105.7×`) | **`10` hops (`740k` cyc) `pop1` / `6` hops (`331k` cyc) `popHalf`** | **`77.03×` (`pop1`) / `97.38×` (`popHalf`), `0` leaks!** |

---

## 2. GPU POD Struct Width Audit (`static_assert`) & `cuobjdump` Resource Usage

### 2.1 Existing 11 Core ABI POD Structs — 100% Bit-for-Bit Unchanged (`0 B` Delta)

Enforced at compile time in [`in4in_abi.cuh`](../engines/in4in_cuda_v08/in4in_abi.cuh#L475-L496) and [`in4in_l1_device.cuh`](../engines/in4in_cuda_v08/in4in_l1_device.cuh#L202-L376). Origin tags live in a dedicated parallel `uint32_t d_l0_origins[L0_CAP]` array (`L0Slot` and `L0BkSlot` remain bit-for-bit `32 B`!).

| GPU POD Struct | `v0.4` `sizeof` | `v0.6` `sizeof` | `v0.7` `sizeof` | **`v0.8` `sizeof`** | Delta | Compile-Time `static_assert` |
|---|---:|---:|---:|---:|---:|---|
| `L0Slot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `in4in_abi.cuh:475` |
| `L0BkSlot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `in4in_abi.cuh:476` |
| `IOMsg` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `in4in_abi.cuh:477` |
| `L1RopeSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `in4in_abi.cuh:478` |
| `L1BitSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `in4in_abi.cuh:479` |
| `L1BitAuxSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `in4in_abi.cuh:480` |
| `BigLimbSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `in4in_abi.cuh:481` |
| `ZEntrySlot` | `32 B` | `32 B` | `32 B` | **`32 B`** | **`0 B`** | `in4in_abi.cuh:482` |
| `BasePtSlot` | `8 B` | `8 B` | `8 B` | **`8 B`** | **`0 B`** | `in4in_abi.cuh:483` |
| `CancelSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `in4in_l1_device.cuh:202` |
| `OrbitSlot` | `64 B` | `64 B` | `64 B` | **`64 B`** | **`0 B`** | `in4in_l1_device.cuh:376` |

### 2.2 `v0.8` Engine Fixed-Slab POD Structs (`RtHeadSlot`: **`16 B` $\to$ `8 B`**!)

Enforced at compile time in [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v08/in4in_rangetable_device.cuh#L781-L852):

| `v0.8` POD Struct | `v0.7` `sizeof` | **`v0.8` `sizeof`** | Align | Slab Footprint | Role & `v0.8` Upgrade |
|---|---:|---:|---:|---:|---|
| **`RtHeadSlot` (PACKED -50%!)** | `16 B` | **`8 B`** | `8 B` | **`1.0 MiB`** *(was `2.0 MiB`)* | `uint64_t`: `epoch:12 \| head20:20 \| sym_mask32:32`, single `LDG.E.64` (`2×` L2 density!) |
| **`d_l0_origins` (NEW parallel)** | — | **`4 B / slot`** | `4 B` | `L0_CAP × 4 B` | Parallel `uint32_t` `54A` origin array; only touched on `DUP_POS`/`DUP_NEG` (`0 B` on `L0Slot`!) |
| `RwNodeSlot` / `RwAffSlot` | `16 / 32 B` | **`16 / 32 B`** | `16 B` | `1.0 / 2.0 MiB` | `aff_flags` in padding byte + 64-bit affine summary ($\pm 10^{18}$) |
| `DagRopeSlot` / `DagJumpNode` | `64 / 32 B` | **`64 / 32 B`** | `16 B` | `64.0 / 0.125 MiB` | 4×16B AVL RLE rope + L2-hot stackless left-spine binary-lifting (`H >= 48`) |
| `RtRecSlot` | `32 B` | **`32 B`** | `16 B` | `16.0 MiB` | `(p, [lo, hi], q)` + zero-load `p_first`, `p_len32`, `p_fc_kind` |
| `DagEqMemoSlot` / `ZeroEvalSlot` | `64 / 16 B` | **`64 / 16 B`** | `16 B` | `4.0 / 2.0 MiB` | 4-way `slice_eq` & `[0]`-spine `zero_eval_memo` caches |
| `GcK1MemoSlot` / `GcWordOrdSlot` | `32 / 16 B` | **`32 / 16 B`** | `16 B` | `1.0 / 0.5 MiB` | `k=1` blind cut fallback + word order cache |
| `L0RwSlot` / `L0BkRwSlot` | `8 / 32 B` | **`8 / 32 B`** | `8 / 16 B` | Parallel to `L0` | Parallel `RankWordId` slots (`0 B` added to `L0Slot` / `L0BkSlot`) |
| `LeftSpineJumpHeader` / `JumpBlockSlot` | `8 / 128 B` | **`8 / 128 B`** | `8 / 16 B` | `2.0 / 8.0 MiB` | Persistent `BitSlp` `JumpRope` binary-lifting (`15` levels, `0` leaks) |

### 2.3 `cuobjdump --dump-resource-usage` Verification (`LOCAL: 0` Across ALL 7/7 Kernels!)

Captured directly from `cuobjdump --dump-resource-usage build/in4in_full_device_v08.exe` (`sm_89`, `ptxasOptions = -dlcm=cg`):

| CUDA Kernel (`sm_89`) | `REG` | `STACK` | `SHARED` | **`LOCAL`** | `CONSTANT[0]` | `CONSTANT[2]` | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| `k_in4in_omega_coalesced_gpu` | `40` | `128` | `0` | **`0`** | `412` | `0` | **Bit-identical to `v0.4..v0.7`** |
| `k_in4in_batched_eal_gpu` | `40` | `272` | `0` | **`0`** | `472` | `0` | **Bit-identical to `v0.4..v0.7`** |
| `k_in4in_allocator_coalescing_bench` | `56` | `0` | `64` | **`0`** | `428` | `0` | **Bit-identical to `v0.4..v0.7`** |
| `k_test_dag_jumprope_symmask_gpu` | `196` | `464` | `16304` | **`0`** | `744` | `16` | **`8B RtHead` + `DagJumpNode` verified** |
| `k_test_jumprope_fibword_gpu` | `255` | `23080` | `0` | **`0`** | `752` | `16` | **`FibWord(1000)` GPU `JumpRope`** |
| `k_test_cut64_soundness_gpu` | `255` | `32352` | `0` | **`0`** | `768` | `232` | **`3,969/3,969` `Cut64` soundness** |
| `k_in4in_full_device_reduce` | `255` | `33776` | `16584` | **`0`** | `752` | `1864` | **Zero register spills (`LOCAL: 0`)** |

> **Critical `ptxas` ABI Engineering Finding**: During development, extracting `V05_FLAG_AUDIT_GC`'s cold inline audit branches into a shared `__noinline__` helper inside `step_pair` lowered `STACK` by `688 B` (`33776` $\to$ `33088`) **but caused `ptxas` to emit extra caller-save/restore instructions along `step_pair`'s hot register live ranges**, regressing `SqAltF0F1(5)` by **`+3.01 billion` SM cycles (`+14.6%`)** and `Comm4_Sq(2)` by **`+822M` cycles (`+17.6%`)**. Keeping those two audit blocks inline (while isolating Group E7's `audit_orig_fast_comm_exact` cleanly on the `orig_fast_comm` branch) immediately recovered the full `-3.01B` cycle win while preserving `LOCAL: 0`!

---

## 3. Groups A, B, C — Unchanged High-Throughput Warp-Coalesced Baselines

| Benchmark Suite | Metric (`v0.8` Final) | `v0.7` Same-Session | Verification |
|---|---:|---:|---|
| **Group A**: Warp 128B Bump-Arena vs Global FreeList (`65,536` thr) | **`45.660 ms`** vs `5,161.079 ms` (**`113.03×`**), `100.0%` coal, `3.83×` fewer 128B txns | `55.985 ms` (`97.13×`) | `sb_live=0, slot_live=0` (`40960==40960`), `0` leaks |
| **Group B**: `Omega(16,384 × 1k, Warp-128B)` | **`10.536 ms` \| `1.555 GIPS` \| `697.0 GB/s`** \| `100.0%` coal | `13.703 ms` (`1.196 GIPS`) | `peak_l0 = 13` |
| **Group B**: `Omega(65,536 × 1k, Warp-128B)` | **`37.275 ms` \| `1.758 GIPS` \| `788.1 GB/s`** \| `100.0%` coal | `54.217 ms` (`1.209 GIPS`) | `peak_l0 = 13` |
| **Group C**: `tests_eal(1,024 nets)` exact parity | **`3.257 ms` \| `48,370` commits** | `5.468 ms` | **`532 / 532` exact parity** |
| **Group C**: `tests_eal(16,384 nets, Bucket+128B)` | **`1.447 ms` \| `0.498 GIPS` \| `100%` coal \| `100%` unif** | `2.500 ms` (`0.289 GIPS`) | `721,184` commits |
| **Group C**: `tests_eal(65,536 nets, Bucket+128B)` | **`5.946 ms` \| `0.543 GIPS` \| `100%` coal \| `100%` unif** | `6.340 ms` (`0.510 GIPS`) | `3,230,464` commits |

*(Groups A–C kernels are SASS bit-identical to `v0.4..v0.7`; `v0.8`'s faster Group A–C wall times reflect its cooler `55°C` launch clock before sustained heating.)*

---

## 4. Group D — Complete `34 / 34` Full-Device Non-EAL Benchmark Table (`v0.8` vs Same-Session `v0.7` vs `v0.6` vs `v0.4`)

Every single Group D benchmark (`34 / 34`) achieves:
- **`peak_bits = 0`**, **`peak_bp = 0`**, **`peak_ze = 0`**, **`io_msgs = 0`**, **`beta_queries = 0`**, **`100%` exact parity**, **`0` leaks**!
- **`34 / 34` (`100.0%`) SM cycle wins** and **`31 / 34` wall wins** over same-session unmodified `v0.7`!
- **`100.00%` (`4,496 / 4,496`)** `orig_fast_comm` hit rate across all 33 non-Omega benchmarks!

| Benchmark (`34 / 34`) | `v0.8` ms | `v0.8` M-Cyc | `v0.7_ss` ms | `v0.7_ss` M-Cyc | `v0.8` vs `v0.7_ss` (Wall / Cyc) | `v0.8` vs `v0.6` (Cyc) | `v0.8` vs `v0.4` (Wall / Cyc) | `oFC / dComm` | `pkB` (`v0.8` / `v0.7`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `DoubleConj_m(4)` | `268.08` | `443.2` | `257.88` | `474.3` | `0.962×` / **`1.070×`** | `1.109×` | `1.46×` / `1.46×` | `191/191` (`100%`) | **`0`** / `18` |
| `DoubleConj_m(5)` | `226.18` | `554.1` | `239.85` | `584.6` | **`1.060×`** / **`1.055×`** | `1.074×` | `1.85×` / `1.53×` | `245/245` (`100%`) | **`0`** / `18` |
| `DoubleConj_m(6)` | `275.24` | `674.2` | `293.80` | `716.0` | **`1.067×`** / **`1.062×`** | `1.075×` | `1.93×` / `1.58×` | `299/299` (`100%`) | **`0`** / `18` |
| `DoubleConj_m(7)` | `326.58` | `800.3` | `348.60` | `849.7` | **`1.067×`** / **`1.062×`** | `1.063×` | `1.94×` / `1.59×` | `353/353` (`100%`) | **`0`** / `18` |
| `DoubleConj_m(8)` | **`381.27`** | **`934.2`** | `405.86` | `989.4` | **`1.064×`** / **`1.059×`** | `1.064×` | **`1.93×`** / **`1.60×`** | `407/407` (`100%`) | **`0`** / `18` |
| `Min_B68F0_Lin(8)` | `33.85` | `82.8` | `36.59` | `89.0` | **`1.081×`** / **`1.076×`** | `1.109×` | `1.63×` / `1.40×` | `44/44` (`100%`) | **`0`** / `5` |
| `Min_B68F0_Lin(16)` | `63.18` | `154.6` | `67.50` | `164.3` | **`1.068×`** / **`1.062×`** | `1.096×` | `1.83×` / `1.55×` | `92/92` (`100%`) | **`0`** / `5` |
| `Min_B68F0_Lin(24)` | `91.46` | `224.0` | `98.94` | `241.1` | **`1.082×`** / **`1.077×`** | `1.114×` | `1.92×` / `1.59×` | `140/140` (`100%`) | **`0`** / `5` |
| `AltB68B0101_S1(4)` | `87.12` | `213.3` | `96.48` | `235.0` | **`1.107×`** / **`1.102×`** | `1.134×` | `2.21×` / `1.85×` | `30/30` (`100%`) | **`0`** / `16` |
| `AltB68B0101_S1(6)` | `164.42` | `402.8` | `178.33` | `434.5` | **`1.085×`** / **`1.079×`** | `1.109×` | `2.40×` / `2.02×` | `48/48` (`100%`) | **`0`** / `17` |
| `AltB68B0101_S1(8)` | `289.50` | `709.3` | `309.56` | `754.6` | **`1.069×`** / **`1.064×`** | `1.129×` | `2.55×` / `2.15×` | `66/66` (`100%`) | **`0`** / `16` |
| `AltB68B0101_S1(10)` | `485.81` | `1,190.7` | `520.11` | `1,268.0` | **`1.071×`** / **`1.065×`** | `1.183×` | `2.84×` / `2.35×` | `84/84` (`100%`) | **`0`** / `15` |
| `AltB68B0101_S1(12)` | **`814.37`** | **`1,995.5`** | `868.66` | `2,117.9` | **`1.067×`** / **`1.061×`** | `1.128×` | **`2.75×`** / **`2.28×`** | `102/102` (`100%`) | **`0`** / `14` |
| `C2_C2->C4` | `1.20` | `2.7` | `1.23` | `2.8` | **`1.023×`** / **`1.015×`** | `1.035×` | `0.80×` / `0.84×` | `1/1` (`100%`) | **`0`** / `1` |
| `dist_1` | `43.70` | `106.9` | `48.60` | `118.4` | **`1.112×`** / **`1.107×`** | `1.163×` | `1.88×` / `1.58×` | `8/8` (`100%`) | **`0`** / `21` |
| `dist_2` | `51.09` | `125.0` | `57.32` | `139.6` | **`1.122×`** / **`1.117×`** | `1.190×` | `2.08×` / `1.74×` | `10/10` (`100%`) | **`0`** / `24` |
| `dist_3` | `58.78` | `143.9` | `66.08` | `161.0` | **`1.124×`** / **`1.119×`** | `1.156×` | `2.04×` / `1.71×` | `12/12` (`100%`) | **`0`** / `24` |
| `dist_4` | `65.40` | `160.1` | `77.13` | `187.9` | **`1.179×`** / **`1.174×`** | `1.177×` | `2.05×` / `1.74×` | `14/14` (`100%`) | **`0`** / `27` |
| `dist_5` | `77.44` | `177.3` | `83.26` | `202.9` | **`1.075×`** / **`1.144×`** | `1.197×` | `1.98×` / `1.75×` | `16/16` (`100%`) | **`0`** / `28` |
| `dist_6` | `96.99` | `188.9` | `89.07` | `217.1` | `0.918×` / **`1.149×`** | **`1.220×`** | `1.65×` / `1.76×` | `18/18` (`100%`) | **`0`** / `28` |
| `RC2^10` | `19.24` | `46.9` | `20.73` | `50.3` | **`1.077×`** / **`1.072×`** | `1.113×` | `2.45×` / `2.06×` | `4/4` (`100%`) | **`0`** / `15` |
| `RC2^20` | `34.09` | `83.4` | `38.09` | `91.4` | **`1.117×`** / **`1.096×`** | `1.113×` | `3.17×` / `2.62×` | `4/4` (`100%`) | **`0`** / `15` |
| `RC2^40` | **`65.44`** | **`160.2`** | `71.67` | `174.6` | **`1.095×`** / **`1.090×`** | `1.163×` | **`4.12×`** / **`3.44×`** | `4/4` (`100%`) | **`0`** / `13` |
| `SqAltF0F1(1)` | `19.32` | `47.2` | `22.56` | `54.8` | **`1.168×`** / **`1.163×`** | `1.220×` | `2.34×` / `1.96×` | `9/9` (`100%`) | **`0`** / `12` |
| `SqAltF0F1(2)` | `63.98` | `156.6` | `71.02` | `173.0` | **`1.110×`** / **`1.105×`** | `1.151×` | `2.55×` / `2.12×` | `31/31` (`100%`) | **`0`** / `20` |
| `SqAltF0F1(3)` | `254.48` | `623.7` | `273.36` | `666.3` | **`1.074×`** / **`1.068×`** | `1.098×` | `2.51×` / `2.07×` | `81/81` (`100%`) | **`0`** / `30` |
| `SqAltF0F1(4)` | `1,309.44` | `3,209.4` | `1,393.34` | `3,394.7` | **`1.064×`** / **`1.058×`** | `1.115×` | `2.45×` / `2.02×` | `187/187` (`100%`) | **`0`** / `37` |
| **`SqAltF0F1(5)`** | **`8,062.43`** | **`19,756.7`** | `8,879.47` | `21,576.6` | **`1.101×`** / **`1.092×`** | **`1.145×`** | **`3.02×`** / **`2.52×`** | `405/405` (`100%`) | **`0`** / `43` |
| `Comm4_Sq(1)` *(DVFS dip)* | `342.66` | `182.9` | `341.13` | `224.9` | `0.996×` / **`1.230×`** | `1.191×` | `0.73×` / `2.07×` | `26/26` (`100%`) | **`0`** / `20` |
| **`Comm4_Sq(2)`** | **`1,828.33`** | **`4,442.9`** | `2,022.33` | `4,897.5` | **`1.106×`** / **`1.102×`** | `1.126×` | **`1.88×`** / **`1.83×`** | `249/249` (`100%`) | **`0`** / `32` |
| **`Comm4_Sq(3,10k)`** | **`904.40`** | **`2,210.6`** | `1,038.87` | `2,533.0` | **`1.149×`** / **`1.146×`** | `1.148×` | `1.54×` / `1.52×` | `1308/1308` (`100%`) | **`0`** / `45` |
| `FC6_4step` | `65.25` | `159.3` | `73.63` | `179.3` | **`1.128×`** / **`1.126×`** | `1.267×` | `2.09×` / `2.08×` | `4/4` (`100%`) | **`0`** / `38` |
| `FC10_4step` | `96.28` | `235.2` | `107.65` | `262.3` | **`1.118×`** / **`1.115×`** | `1.120×` | `2.29×` / `2.26×` | `4/4` (`100%`) | **`0`** / `41` |
| **`Omega(100k)`** | **`7,969.16`** | **`19,482.2`** | `10,141.69` | `24,711.5` | **`1.273×`** / **`1.268×`** | **`1.221×`** | **`1.21×`** / **`1.14×`** | `1/16667` (`0.0%`) | **`0`** / `25` |
| **33 Non-Omega Sum** | **`16,966.95`** | **`40,598.6`** | `18,498.66` | `44,227.1` | **`1.090×`** / **`1.089×`** | **`1.135×`** | **`2.54×`** / **`2.20×`** | **`4,496/4,496` (`100.0%`)** | **`0`** / `697` |
| **ALL 34 Group D Total** | **`24,936.11`** | **`60,080.8`** | `28,640.35` | `68,938.6` | **`1.149×`** / **`1.147×`** | **`1.162×`** | **`2.115×`** / **`1.854×`** | **`4,497/21,163`** | **`0`** / `722` |
| **Geomean (`34/34`)** | — | — | — | — | **`1.086×`** / **`1.100×`** | — | — | `31/34` w, **`34/34` c** | **`0`** `pkBP`! |

> **Why did `DoubleConj_m(4)`, `dist_6`, and `Comm4_Sq(1)` win in cycles (`1.070×`, `1.149×`, `1.230×`) while showing `0.918×–0.996×` wall?** On RTX 4080 Laptop GPU, the `Comm4_Sq(1)` launch immediately follows `SqAltF0F1(5)` and drops SM boost clock transiently (`534 MHz` vs `659 MHz` in `v0.7_ss`), and `DoubleConj_m(4)` is the very first Group D launch ramping out of idle (`1,653 MHz` vs `1,839 MHz`); `dist_6` dipped briefly to `1,948 MHz`. Clock-independent `clock64()` SM cycles prove **`v0.8` won all `34 / 34` (`100.0%`) Group D benchmarks**!

---

## 5. Group E Verification Suite (`E1..E7`) & Honest Architectural Trade-Offs

### 5.1 Group E1 (`Cut64`) & Group E2 (`V04_FLAG_BETA_UNCOND` Ablation)

- **Group E1 (`k_test_cut64_soundness_gpu`)**: **`3,969 / 3,969`** (`1,675` eq + `2,294` ne), **`0` mismatches**, **`0` leaks**, `LOCAL: 0`.
- **Group E2 (`DoubleConj_m(8)` `V04_FLAG_BETA_UNCOND` ablation)**: **`4,160.63 ms` (`10.172B` cyc)** vs `v0.7_ss` `4,812.85 ms` (`11.737B` cyc) $\to$ **`1.157×` wall / `1.154×` cycles faster**, `BetaQuery = 0`, `100%` parity, `0` leaks.

### 5.2 Group E3 (`15` Extra A/B Pairs: `v0.8` vs Same-Session `v0.7` vs Internal `v0.4`)

| Benchmark (`15` Pairs) | `v0.8` ms | `v0.8` M-Cyc | `v0.7_ss` ms | `v0.7_ss` M-Cyc | `v0.8` vs `v0.7_ss` (W/C) | `v0.8` vs `v0.4` (Cyc) | `oFC / dComm` | `pkB` (`v0.8`/`v0.7`) | `gc` (`v0.8`/`v0.7`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AltS1(14)` | **`1,322.59`** | **`3,232.4`** | `1,392.15` | `3,394.5` | **`1.053×`** / **`1.050×`** | **`2.236×`** | `120/120` (`100%`) | **`0`** / `14` | `521` / `515` |
| `D(AltS1(6))` | **`241.76`** | **`590.9`** | `257.71` | `627.6` | **`1.066×`** / **`1.062×`** | **`2.113×`** | `60/96` (`62.5%`) | **`0`** / `17` | `215` / `209` |
| `D(AltS1(4))` | **`118.43`** | **`288.9`** | `125.09` | `304.9` | **`1.056×`** / **`1.055×`** | **`1.972×`** | `38/62` (`61.3%`) | **`0`** / `18` | `121` / `115` |
| `MinB68(32)` | **`121.00`** | **`295.6`** | `129.13` | `314.7` | **`1.067×`** / **`1.064×`** | **`1.372×`** | `188/188` (`100%`) | **`0`** / `5` | `128` / `128` |
| `SqAlt1_LApp` | **`211.62`** | **`517.2`** | `217.96` | `531.5` | **`1.030×`** / **`1.028×`** | **`1.031×`** | `51/54` (`94.4%`) | **`0`** / `11` | `114` / `114` |
| `MinB68_4_LApp` | **`526.31`** | **`1,286.1`** | `542.59` | `1,319.9` | **`1.031×`** / **`1.026×`** | `0.931×` | `122/162` (`75.3%`) | **`0`** / `12` | `8` / `0` |
| `DRD_abelian` | **`3.53`** | **`8.4`** | `3.89` | `9.4` | **`1.103×`** / **`1.113×`** | **`1.015×`** | `4/5` (`80.0%`) | **`0`** / `7` | `0` / `0` |
| `M0_dir_cex` | **`7.28`** | **`17.6`** | `7.62` | `18.5` | **`1.047×`** / **`1.046×`** | `0.977×` | `3/13` (`23.1%`) | **`0`** / `9` | `0` / `0` |
| `C2_C2_C2` | **`4.07`** | **`9.7`** | `4.14` | `10.0` | **`1.018×`** / **`1.024×`** | `0.987×` | `5/5` (`100%`) | **`0`** / `5` | `0` / `0` |
| `SelfApp_Dup` | `1.57` | **`3.4`** | `1.49` | `3.5` | `0.951×` / **`1.029×`** | `0.985×` | `1/1` (`100%`) | **`0`** / `1` | `0` / `0` |
| `T_swap(4)` | **`9.81`** | **`23.8`** | `10.26` | `24.8` | **`1.046×`** / **`1.045×`** | `0.963×` | `30/47` (`63.8%`) | **`0`** / `10` | `0` / `0` |
| `nest_L_k3_d4` *(tainted fallback)* | `173.09` | `423.0` | `165.81` | `404.3` | `0.958×` / `0.956×` | `0.859×` | `1031/1690` (`61.0%`) | **`43`** / `65` | `0` / `0` |
| *Subtotal (12 non-`Tower1`)* | **`2,741.05`** | **`6,697.0`** | `2,857.85` | `6,963.6` | **`1.043×`** / **`1.040×`** | **`1.733×`** | `1,653/2,443` | **`43`** / `174` | `1,107` / `1,081` |
| `Tower1(I)` *(zero-BitSlp trade-off)* | `188.18` | `459.8` | `173.19` | `421.8` | `0.920×` / `0.917×` | `0.796×` | `507/546` (`92.9%`) | **`0`** / `49` | `510` / `0` |
| `Tower1(K_I)` *(zero-BitSlp trade-off)* | `2,974.96` | `7,272.7` | `2,478.27` | `6,045.2` | `0.833×` / `0.831×` | `0.784×` | `8673/9340` (`92.9%`) | **`0`** / `201` | `15,424` / `0` |
| `Tower1(C2C2)` *(zero-BitSlp trade-off)* | `8,062.15` | `19,710.0` | `7,012.46` | `17,064.5` | `0.870×` / `0.866×` | `0.807×` | `22456/24180` (`92.9%`) | **`0`** / `568` | `41,762` / `0` |
| **All 15 E3 Aggregate** | `13,966.34` | `34,139.6` | `12,521.78` | `30,495.2` | `0.897×` / `0.893×` | `0.983×` | **`33,289/36,509` (`91.2%`)** | **`43`** / `992` | `58,803` / `1,081` |

> **Honest Engineering Note on `Tower1(I/K_I/C2C2)`**: Exactly matching the zero-`BitSlp` architectural trade-off observed in `55F` (`in4in_gpu_slab_rs v0.8.5`), skipping eager `base_pt` on `Tower1(C2C2)` eliminates all **`568` `BitSlp` nodes** (`818 → 0` across the three `Tower1` terms) and resolves `92.87%` (`22,456/24,180`) of `dup_comm` via `O(1)` `orig_fast_comm`, but routes `41,762` deep same-origin `dup_ann` pairs (where `L1Rope` depth exceeds `Cut64`'s 64-step budget) through `decide_pair_ord_locked`'s single-lane `rt_lock` instead of 32-lane parallel `base_pt` lookups — costing `+15.5%` cycles (`0.866×`) on `Tower1(C2C2)` in exchange for 100% zero-`BitSlp` operation. On the remaining 12 E3 benchmarks, `v0.8` wins **`11 / 12`** in SM cycles (`1.040×` aggregate)!

### 5.3 Group E4 (`tests` 538 / 538 Real Non-EAL Corpus)

- **`538 / 538` exact parity**, **`0` leaks**, **`BetaQuery = 0`**, **`orig_fast_comm = 358 / 377` (`94.96%`)**!
- **SM Cycles**: **`4.597B`** (`v0.8`) vs `5.027B` (`v0.7_ss`) $\to$ **`1.093×` faster (`-429M` SM cycles saved!)**.
- **L1 & Memory Savings**: `l1_steps` dropped `302,288 → 292,174` (`-3.3%`), `pkb_sum = 167` (down `-76.2%` from `v0.4`'s `703`), `io = 28` (`v0.4`: `48`), `cut64` resolved `1,904` lock-free pairs (vs `63` in `v0.7_ss`!).
- **Wall-Time DVFS Note**: Wall time was `2,326.36 ms` vs `2,149.71 ms` (`0.924×`) purely because RTX 4080 Laptop GPU idled down between 538 micro-launches (`4.597B / 2.326s = 1,976 MHz` avg vs `2,338 MHz` in `v0.7_ss`), confirmed by `v0.8`'s own internal `v0.4` reference clocking `2,234.49 ms` at `4.458B` cycles (`1,995 MHz`) vs `v0.7_ss`'s internal `v0.4` at `2,049.57 ms` / `4.830B` cycles (`2,357 MHz`).

### 5.4 Group E5 (`RangeTable_DAG` Inline GPU Oracle Audit — `3,979 / 3,979`, `0` Mismatches!)

In `V05_MODE_AUDIT_DIRECT` (`Cut64` disabled, `RangeTable_DAG` audited directly against exact `BitSlp` on GPU):
- **Total Checked**: **`3,979 / 3,979`** (**+107 MORE audited checks than `v0.7`'s `3,872`**, because zero-`BitSlp` routes `base_pt`-skipped queries directly into `RangeTable_DAG`!), **`0` mismatches**, **`13 / 13` exact parity**, **`0` leaks**!
- Breakdown: `T_swap(4)` (`40`), `T_swap(4)_LApp` (`3,178`), `nest_L_k3_d4` (`8`, `tainted=1` fallback verified), `AltS1(8)` (`178`), `Comm4_Sq(1)` (`96`), `SqAltF0F1(2)` (`75`), `D(AltS1(3))` (`74`), `D(AltS1(4))` (`113`), `D(AltS1(6))` (`193`), `utTowerB2Sol(4)` (`4`), `utS284` (`5`), `utUA` (`5`), `utUA_utUA_I` (`10`).

### 5.5 Group E6 (`JumpRope` `FibWord(100..1000)` + `DagJumpNode` + `8B` Packed `RtHead::sym_mask32`)

- **E6a `k_test_jumprope_fibword_gpu` (`5,690.37 ms`)**: **`5 / 5`** checkpoints + **`20 / 20`** consecutive `FibWord(981..1000)` pops (`max_hops = 10`), **`191,368` GPU hops saved**, `peak_jumpblocks = 990 → 0 live`, **`0` leaks**:
  - **`FibWord(1000)`** (`694`-bit `BigInt`, `209` decimal digits `70330367711422815821...`, `left_depth = 991`): `pop1` **`10` hops vs `992` naive (`77.03×` `clock64()` GPU speedup!)**, `popHalf` **`6` hops vs `500` naive (`97.38×` GPU speedup!)**, `pop3q` `6` vs `250` hops!
- **E6b `k_test_dag_jumprope_symmask_gpu` (`1.660 ms`)**: **`rt_head_bytes = 8`**, `deep_height = 60`, **`14 / 14`** `DagJump` probes (`0` mismatches, `12` jumps), **`24 / 24`** `sym_mask32` stack checks (`0` pre/post-reset mismatches, `10` fast-rejects), **`0` leaks**!

### 5.6 NEW Group E7 — GPU 3-Way `orig_fast_comm` & `dup_ann` Exact `BitSlp` Oracle Audit (`19,302 / 19,302`, `0` Mismatches!)

In `V08_MODE_AUDIT_ORIG` (`V08_FLAG_AUDIT_ORIG_COMM`), **every** `orig_fast_comm` fires an exact 3-way `BitSlp` post-stabilization oracle check (`eval_query_pair_post_stab_ord != 0`) AND **every** `dup_ann` asserts `!(oa != 0 && ob != 0 && oa != ob)` directly inside `k_in4in_full_device_reduce` on GPU:

| Group E7 GPU Oracle Target | GPU ms (Audit) | `orig_fast_comm / dup_comm` | `oFC` Hit Rate | `dup_ann` Audited | Total GPU Audited | Mismatches | Parity / 0-Leak |
|---|---:|---:|---:|---:|---:|---:|---|
| `D(D)_2k` *(self-duplicating witness)* | `158.75` | `1 / 333` | `0.30%` | `665` | `666` | **`0`** | OK / OK |
| `RC2^40` | `211.09` | `4 / 4` | **`100.00%`** | `129` | `133` | **`0`** | OK / OK |
| `DoubleConj(8)` | `411.76` | `407 / 407` | **`100.00%`** | `662` | `1,069` | **`0`** | OK / OK |
| `Min_B68(24)` | `101.79` | `140 / 140` | **`100.00%`** | `265` | `405` | **`0`** | OK / OK |
| `AltS1(12)` | `1,570.05` | `102 / 102` | **`100.00%`** | `535` | `637` | **`0`** | OK / OK |
| `dist_6` | `79.56` | `18 / 18` | **`100.00%`** | `171` | `189` | **`0`** | OK / OK |
| `FC10_4step` | `173.11` | `4 / 4` | **`100.00%`** | `175` | `179` | **`0`** | OK / OK |
| `SqAltF0F1(4)` | `3,064.40` | `187 / 187` | **`100.00%`** | `1,231` | `1,418` | **`0`** | OK / OK |
| `SqAltF0F1(5)` | `21,621.00` | `405 / 405` | **`100.00%`** | `4,526` | `4,931` | **`0`** | OK / OK |
| `Comm4_Sq(2)` | `4,290.02` | `249 / 249` | **`100.00%`** | `1,707` | `1,956` | **`0`** | OK / OK |
| `Comm4_Sq(3,10k)` | `953.98` | `1,308 / 1,308` | **`100.00%`** | `1,818` | `3,126` | **`0`** | OK / OK |
| `D(AltS1(6))` *(mixed self-dup)* | `410.24` | `60 / 96` | `62.50%` | `251` | `311` | **`0`** | OK / OK |
| `SqAlt1_LApp` *(mixed LApp)* | `222.97` | `51 / 54` | **`94.44%`** | `602` | `653` | **`0`** | OK / OK |
| **`tests` Real Corpus (`538 / 538`)** | `2,182.17` | `358 / 377` | **`94.96%`** | `3,271` | `3,629` | **`0`** | **538/538** / OK |
| **E7 GRAND TOTAL (`551` GPU runs)** | `35,440.88` | **`3,294 / 3,684`** | **`89.41%`** | **`16,008`** | **`19,302`** | **`0`** | **`100%` PASS** |

---

## 6. Hard Invariants Checklist & Reproducibility

| Hard Invariant | Verified Result |
|---|---|
| Compiler warnings (`nvcc 12.8`, `-arch=sm_89`, `/W4`) | **`0` warnings, `0` errors** |
| `cuobjdump --dump-resource-usage` `LOCAL` across ALL 7 kernels | **`LOCAL: 0` on 7/7 kernels** |
| `11/11` core ABI POD structs unchanged (`static_assert`) | **Verified (`0 B` delta across all 11 structs)** |
| `sizeof(RtHeadSlot) == 8` (`static_assert` + E6b runtime check) | **Verified (`8 B`, `rt_heads`: `2.0 MiB → 1.0 MiB`)** |
| Zero-`BitSlp` Group D (`34 / 34`) | **`peak_bits = 0`, `peak_bp = 0`, `peak_ze = 0`, `io_msgs = 0` on 34/34!** |
| `BetaQuery` across entire suite | **`0` (`total_v08_beta_queries = 0`)** |
| Memory leaks across all slabs (`L0`, `L1Rope`, `BitSlp`, `BigLimb`, `JumpBlock`, `Superblock`) | **`0` leaks across all 1,757 runs** |
| Preserved `v0.7` exact parity (`C=532, D=34, E2=1, E3=15, E4=538, E5=13, E6=73`) | **`1,206 / 1,206` PASS** + `3,969` E1 + `3,979` E5 |
| NEW Group E7 GPU `orig_fast_comm` & `dup_ann` exact `BitSlp` oracle | **`551 / 551` PASS (`19,302 / 19,302` audited, `0` mismatches!)** |

### One-Command Rebuild & Verification

- **Source Directory**: [`engines/in4in_cuda_v08/`](../engines/in4in_cuda_v08/) — Clean `nvcc 12.8` (`sm_89`) CUDA `v0.8` source (10 source/script files, `0` warnings, `LOCAL: 0`).
- **Official RTX 4080 JSON Telemetry**: [`engines/in4in_cuda_v08/rtx4080_v08_results.json`](../engines/in4in_cuda_v08/rtx4080_v08_results.json)
- **Clean One-Command Rebuild & Verification** (Windows + RTX 4080 / `sm_89`, emitting `engines/in4in_cuda_v08/build/rtx4080_v08_results.json`):
  ```powershell
  .\engines\in4in_cuda_v08\build_and_run.ps1
  ```
