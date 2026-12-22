# Candidate 101 (`s8s10-cdd101`) — Sprint 47 Track 47F: `in4in_cuda_v04` Beta-Free GPU Engine & Real RTX 4080 Benchmark Report

**Date**: 2026-12-22  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, SM 8.9, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 (`cl 19.44`) — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -dlcm=cg -Xcompiler "/W4 /EHsc"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v04/`](../engines/in4in_cuda_v04/)  
**Baseline Reference**: Unmodified [`engines/in4in_cuda_v03/`](../engines/in4in_cuda_v03/) compiled in an isolated build directory

---

## 1. Executive Summary

`in4in_cuda_v04` ports all three mathematically proved Sprint 45–46 (`in4in_gpu_slab_rs v0.8.0` `V08Config::v08_sound()`) optimizations directly into the full-device, zero-host-roundtrip NVIDIA CUDA GPU engine (`in4in_cuda_v03` → `in4in_cuda_v04`) with **zero GPU POD struct growth (11/11 structs unchanged)** and **zero PTX local-memory spilling**:

1. **`CoalescedO1` Beta-Free `[w]X`** (`Germs` Low-Region Unobservability, PR #7 & Track 45B): Completely eliminates `WaitBeta` and `BetaQuery` on GPU (`BetaQuery = 0`, **`-100.0%`** across every benchmark and corpus term), while preserving $O(1)$ `X · X^k` rope coalescing via `lead0` affine metadata packed into spare `L1RopeSlot` bits (`0` extra bytes) and `DyadInt` bounds — preventing a **`31.67×` real RTX 4080 GPU wall-clock (`31.72×` SM-cycle) blowup** that naive unconditional `[w]X` causes on `DoubleConj_m(8)`.
2. **`FreeRack` `orig_comm_fast`** (PR #8): $O(1)$ `DupPos >< DupNeg` COMM verdict whenever two duplicating fans carry distinct non-zero static origin IDs (`a_orig != 0 && b_orig != 0 && a_orig != b_orig`), bypassing Layer-1 `PairQuery` allocation and BitSlp traversal completely.
3. **`Cut64` (`L1B`) + `DyadInt` Stackless Fast-Path** (Track 45A/45B): Zero-recursion 64-bit register exact & monotone dyadic-interval cut evaluation (`eval_cut64_stackless`, `cut64_apply_two_decide`, `cut64_loop_decide`) invoked directly inside Layer-0 GPU warp kernels before `p_ja` / `WaitPair` allocation.

### Headline Real RTX 4080 Results (Same-Session Idle P0 `2415–2445 MHz`, `53.4 W`, `74–75°C`)

| Metric | `in4in_cuda_v03` (Baseline) | `in4in_cuda_v04` (Beta-Free) | Improvement |
|---|---:|---:|---:|
| **Total `BetaQuery` across entire suite** | `> 0` (`283` on `tests`, `93` on `Tower1`, `114` on `AltS1(14)`, `43` on `MinB68(32)`) | **`0` (every single run)** | **`-100.0%`** |
| **Exact BLC Parity & Zero-Leak Audit** | `566/566` (`532` EAL + `34` Group D) | **`1,115/1,115`** (`532` EAL + `34` Group D + `11` E3 + `538` `tests`) + **`3,969/3,969`** GPU Cut64 pairs | **100% Parity, 0 Leaks** |
| **`Min_B68F0_Lin(32)` GPU Wall-Clock / SM Cycles** | `839.49 ms` (`2.045B` cyc) | **`165.67 ms`** (`0.403B` cyc) | **`5.07×` GPU speedup** |
| **`Min_B68F0_Lin(32)` L1 Steps / Peak Z-Trie** | `216,954` L1 / `28,945` ZE | **`36,178` L1 / `3,034` ZE** | **`-83.3%` L1 (`6.00×`), `-89.5%` ZE (`9.54×`)** |
| **`Min_B68F0_Lin(8..32)` Asymptotic Scaling** | L1 $\sim u^{1.867}$, GPU ms $\sim k^{1.652}$ | **L1 $\sim u^{1.136}$ ($k^{0.990}$), GPU ms $\sim k^{1.003}$** | **Quadratic $\to$ Exact Linear $O(k)$** |
| **`dist_1..6` GPU Wall-Clock / L1 Steps / Peak Bits** | `95.94..198.52 ms` | **`58.23..118.15 ms`** | **`1.60×–1.68×` GPU**, `-31.6%..-34.8%` L1, `-80.1%..-85.5%` Bits |
| **`AltB68B0101_S1(4..14)` GPU Wall-Clock / L1 / ZE** | `182.76..3,788.82 ms` | **`136.17..2,583.10 ms`** | **`1.34×–1.47×` GPU**, `-26.0%..-33.8%` L1, `-38.9%..-47.7%` ZE |
| **`SqAltF0F1(1..5)` GPU Wall-Clock / BigLimbs (`d=5`)** | `22,490.85 ms` (`d=5`), `528` BigLimbs | **`17,801.76 ms` (`d=5`), `0` BigLimbs** | **`1.26×–1.39×` GPU**, `-21.0%..-30.7%` L1, **`-100%` BigLimbs** |
| **`Comm4_Sq(1, 2, 3-10k)` GPU Wall-Clock / L1** | `432.49 / 4,177.09 / 1,620.83 ms` | **`368.79 / 3,229.95 / 1,404.61 ms`** | **`1.15×–1.29×` GPU**, `-21.9%..-31.1%` L1, `-89.6%` Bits (`d=3`) |
| **33 Non-Omega Group D Aggregate GPU Time / L1** | `42,024.01 ms` / `9,855,959` L1 | **`32,639.96 ms` / `7,429,721` L1** | **`1.288×` GPU (`-22.3%`)**, **`-24.6%` L1** |
| **All 34 Group D Aggregate (incl. `Omega(100k)`)** | `50,567.75 ms` / `10,889,332` L1 | **`41,588.16 ms` / `8,396,429` L1** | **`1.216×` GPU (`-17.8%`)**, **`-22.9%` L1**, **`-57.3%` Peak BasePt** |
| **Real `tests` Non-EAL Corpus (`538/538` terms)** | `2,147.10 ms`, `386,680` L1, `283` bQ, `362` IO | **`1,919.67 ms`, `305,293` L1, `0` bQ, `51` IO** | **`1.12×` GPU**, `-21.0%` L1, **`-100%` bQ**, **`-85.9%` IO** |
| **`DoubleConj_m(8)` Ablation (`CoalescedO1` vs Uncond `[w]X`)** | Naive Uncond `[w]X`: `17,239.41 ms` (`42.04B` cyc), `80,515` L1, `3,987` ZE | **`CoalescedO1`: `544.32 ms` (`1.33B` cyc), `59,468` L1, `2,206` ZE** | **`31.67×` GPU wall (`31.72×` cycles)** blowup prevented |
| **`Tower1(I / K_I / C2C2)` (`AllLapp`, `uni.blc`)** | `93` bQ, `93` IO, `3,676` sum ZE | **`0` bQ, `0` IO, `116` sum ZE (`31,636` `oK`)** | **`-100%` bQ, `-100%` IO, `-96.8%` ZE** |

---

## 2. GPU POD Struct Width Audit (`static_assert`) & PTX Resource Usage

All 11 hardware POD structs are enforced at compile time via `static_assert(sizeof(...))` and `static_assert(offsetof(...))` in [`in4in_abi.cuh`](../engines/in4in_cuda_v04/in4in_abi.cuh#L454-L475) and [`in4in_l1_device.cuh`](../engines/in4in_cuda_v04/in4in_l1_device.cuh#L62-L63). Zero bytes were added to any slab structure:

| GPU POD Struct | `v0.3` `sizeof` | `v0.4` `sizeof` | Alignment | Delta | v0.4 Zero-Byte Packing Notes |
|---|---:|---:|---:|---:|---|
| `L0Slot` | `32 B` | **`32 B`** | `16 B` | `0 B` | Exact 4 slots per 128B L2 cache line |
| `L0BkSlot` | `32 B` | **`32 B`** | `16 B` | `0 B` | `w[0..3]` ropes, `w[4]=orig_id`, `w[5]=base_pt_idx` |
| `IOMsg` | `32 B` | **`32 B`** | `16 B` | `0 B` | Unchanged; `IO_OP_BETA_REQ` never emitted in `v0.4` |
| `L1RopeSlot` | `64 B` | **`64 B`** | `16 B` | `0 B` | Bit 31 of `kind_depth` = `ROPE_FLAG_SH_CLAMPED`; spare `m_or_d` / `k_or_exp_lo` hold packed `lead0(pop0, push0)` |
| `L1BitSlot` | `64 B` | **`64 B`** | `16 B` | `0 B` | Unchanged |
| `L1BitAuxSlot` | `64 B` | **`64 B`** | `16 B` | `0 B` | Unchanged |
| `BigLimbSlot` | `64 B` | **`64 B`** | `16 B` | `0 B` | Unchanged |
| `ZEntrySlot` | `32 B` | **`32 B`** | `16 B` | `0 B` | Unchanged |
| `BasePtSlot` | `8 B` | **`8 B`** | `8 B` | `0 B` | Unchanged |
| `CancelSlot` | `64 B` | **`64 B`** | `16 B` | `0 B` | Flat seqlock table unchanged |
| `OrbitSlot` | `64 B` | **`64 B`** | `16 B` | `0 B` | Flat seqlock table unchanged |

### `cuobjdump --dump-resource-usage` (`sm_89` SASS Comparison)

| Kernel Function | `v0.3` Resources | `v0.4` Resources | Delta |
|---|---|---|---|
| `k_in4in_allocator_coalescing_bench` | `REG:56 STACK:0 SHARED:64 LOCAL:0` | `REG:56 STACK:0 SHARED:64 LOCAL:0` | Identical (`0 B`) |
| `k_in4in_omega_coalesced_gpu` | `REG:40 STACK:128 SHARED:0 LOCAL:0` | `REG:40 STACK:128 SHARED:0 LOCAL:0` | Identical (`0 B`) |
| `k_in4in_batched_eal_gpu` | `REG:40 STACK:272 SHARED:0 LOCAL:0` | `REG:40 STACK:272 SHARED:0 LOCAL:0` | Identical (`0 B`) |
| `k_in4in_full_device_reduce` | `REG:255 STACK:32912 SHARED:272 LOCAL:0` | `REG:255 STACK:32960 SHARED:272 LOCAL:0` | `+48 B` stack, `0` local mem |
| `k_test_cut64_soundness_gpu` *(new)* | — | `REG:255 STACK:32368 SHARED:0 LOCAL:0` | On-GPU Cut64 unit test |

---

## 3. Groups A, B, C: Batched Throughput & Memory Coalescing Parity

Batched EAL and allocator kernels are unchanged and retain full RTX 4080 saturation and 100% 128B coalescing:

| Benchmark | `v0.3` (Same-Session Idle) | `v0.4` (Same-Session Idle) | Coalescing / Uniformity / Parity |
|---|---:|---:|---|
| **Group A**: Global FreeList vs Per-Warp 128B Arena (`65,536` thr) | `5,962.72 ms` $\to$ `53.04 ms` (`112.42×`) | `5,911.82 ms` $\to$ `52.05 ms` (**`113.58×`**) | `26.2% → 100.0%` coal, `3.82×` fewer 128B txns, `40,960==40,960`, `leak_free=true` |
| **Group B**: `Omega(16,384 × 1k, AoS)` | `22.830 ms` (`0.718 GIPS`) | `21.669 ms` (`0.756 GIPS`) | `25.0%` coal, `peak_l0 = 13` |
| **Group B**: `Omega(16,384 × 1k, Warp-128B)` | `13.607 ms` (`1.204 GIPS`, `539.7 GB/s`) | `12.529 ms` (**`1.308 GIPS`**, **`586.2 GB/s`**) | **`100.0%` coal**, `peak_l0 = 13` |
| **Group B**: `Omega(65,536 × 1k, Warp-128B)` | `51.627 ms` (`1.269 GIPS`, `569.0 GB/s`) | `52.996 ms` (**`1.237 GIPS`**, **`554.3 GB/s`**) | **`100.0%` coal**, `peak_l0 = 13` |
| **Group C**: `tests_eal(1,024 nets, Parity)` | `5.113 ms`, **`532/532`** | `4.988 ms`, **`532/532`** | **100% exact BLC parity** |
| **Group C**: `tests_eal(16,384, Unsort+AoS)` | `4.806 ms` (`0.174 GIPS`) | `5.121 ms` (`0.163 GIPS`) | `25.0%` coal, `0.1%` unif |
| **Group C**: `tests_eal(16,384, Bucket+128B)` | `1.839 ms` (`0.392 GIPS`) | `1.915 ms` (`0.377 GIPS`) | **`100.0%` coal, `100.0%` unif** |
| **Group C**: `tests_eal(65,536, Bucket+128B)` | `6.683 ms` (`0.483 GIPS`) | `6.983 ms` (`0.463 GIPS`) | **`100.0%` coal, `100.0%` unif** |

---

## 4. Group D: Complete 34-Benchmark Head-to-Head RTX 4080 Table (`v0.3` vs `v0.4`)

All 34 benchmarks executed 100% on-GPU in a single kernel launch (`<<<1, 32>>>`, zero host roundtrips), verified bit-for-bit against the unmodified `V04_MODE_BASELINE` CPU golden reference (with `Min_B68F0_Lin(8)` and `AltB68B0101_S1(4)` additionally cross-checked against `LCP_MODE_OFF`), achieving **`34/34` `Par=OK`, `34/34` `0Lk=OK`, and `BetaQuery = 0` on all 34/34 runs**.

| Benchmark | `v0.3` GPU ms | `v0.4` GPU ms | GPU Speedup | `v0.3` L1 Steps | `v0.4` L1 Steps | L1 $\Delta$ | `v0.3` IO | `v0.4` IO (`bQ=0`) | `v0.4` `oK` | `v0.4` `c64` | `v0.3` $\to$ `v0.4` Peak ZE ($\Delta$) | `v0.3` $\to$ `v0.4` Peak Bits ($\Delta$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `DoubleConj_m(4)` | `288.93` | `290.29` | `1.00×` | `36,598` | `32,815` | `-10.3%` | `55` | `67` | `191` | `3` | `1,856 → 1,512` (`-18.5%`) | `277 → 281` (`+1.4%`) |
| `DoubleConj_m(5)` | `281.69` | `290.80` | `0.97×` | `42,189` | `38,641` | `-8.4%` | `56` | `82` | `245` | `3` | `2,013 → 1,743` (`-13.4%`) | `348 → 347` (`-0.3%`) |
| `DoubleConj_m(6)` | `348.61` | `361.65` | `0.96×` | `48,253` | `45,191` | `-6.3%` | `60` | `98` | `299` | `3` | `1,985 → 1,948` (`-1.9%`) | `366 → 385` (`+5.2%`) |
| `DoubleConj_m(7)` | `434.82` | `441.60` | `0.98×` | `55,743` | `51,637` | `-7.4%` | `69` | `113` | `353` | `3` | `2,498 → 2,054` (`-17.8%`) | `463 → 457` (`-1.3%`) |
| `DoubleConj_m(8)` | `507.24` | `544.32` | `0.93×` | `61,964` | `59,468` | `-4.0%` | `78` | `129` | `407` | `3` | `2,866 → 2,206` (`-23.0%`) | `521 → 477` (`-8.4%`) |
| `Min_B68F0_Lin(8)` | `83.21` | **`41.72`** | **`1.99×`** | `22,586` | **`9,182`** | **`-59.3%`** | `23` | `9` | `44` | `0` | `2,537 → 685` (**`-73.0%`**) | `186 → 47` (**`-74.7%`**) |
| `Min_B68F0_Lin(16)` | `231.73` | **`82.78`** | **`2.80×`** | `65,916` | **`18,111`** | **`-72.5%`** | `42` | `17` | `92` | `0` | `8,160 → 1,441` (**`-82.3%`**) | `472 → 102` (**`-78.4%`**) |
| `Min_B68F0_Lin(24)` | `470.48` | **`127.83`** | **`3.68×`** | `130,195` | **`27,248`** | **`-79.1%`** | `62` | `26` | `140` | `0` | `16,903 → 2,246` (**`-86.7%`**) | `815 → 159` (**`-80.5%`**) |
| `AltB68B0101_S1(4)` | `182.76` | **`136.17`** | **`1.34×`** | `40,370` | **`29,864`** | **`-26.0%`** | `81` | `41` | `30` | `6` | `3,276 → 2,001` (`-38.9%`) | `543 → 450` (`-17.1%`) |
| `AltB68B0101_S1(6)` | `412.69` | **`289.30`** | **`1.43×`** | `84,539` | **`56,055`** | **`-33.7%`** | `127` | `81` | `48` | `6` | `6,750 → 3,531` (`-47.7%`) | `1,353 → 790` (`-41.6%`) |
| `AltB68B0101_S1(8)` | `794.36` | **`547.54`** | **`1.45×`** | `152,941` | **`101,316`** | **`-33.8%`** | `183` | `121` | `66` | `6` | `11,713 → 6,280` (`-46.4%`) | `2,558 → 1,585` (`-38.0%`) |
| `AltB68B0101_S1(10)` | `1,384.78` | **`969.60`** | **`1.43×`** | `256,230` | **`173,216`** | **`-32.4%`** | `237` | `173` | `84` | `6` | `18,140 → 10,038` (`-44.7%`) | `4,326 → 2,769` (`-36.0%`) |
| `AltB68B0101_S1(12)` | `2,366.53` | **`1,640.98`** | **`1.44×`** | `416,013` | **`283,828`** | **`-31.8%`** | `310` | `233` | `102` | `6` | `26,664 → 15,021` (`-43.7%`) | `6,665 → 4,401` (`-34.0%`) |
| `C2_C2->C4` | `0.93` | `0.96` | `0.97×` | `132` | `131` | `-0.8%` | `0` | `0` | `1` | `0` | `2 → 2` (`0.0%`) | `3 → 3` (`0.0%`) |
| `dist_1` | `95.94` | **`58.23`** | **`1.65×`** | `20,000` | **`13,044`** | **`-34.8%`** | `41` | `19` | `8` | `0` | `1,575 → 697` (`-55.7%`) | `236 → 47` (**`-80.1%`**) |
| `dist_2` | `123.00` | **`76.76`** | **`1.60×`** | `27,429` | **`18,753`** | **`-31.6%`** | `56` | `28` | `10` | `0` | `2,506 → 1,397` (`-44.3%`) | `280 → 51` (**`-81.8%`**) |
| `dist_3` | `143.00` | **`88.13`** | **`1.62×`** | `31,841` | **`21,553`** | **`-32.3%`** | `69` | `33` | `12` | `0` | `2,825 → 1,610` (`-43.0%`) | `333 → 56` (**`-83.2%`**) |
| `dist_4` | `162.39` | **`99.01`** | **`1.64×`** | `35,896` | **`24,146`** | **`-32.7%`** | `82` | `40` | `14` | `0` | `3,161 → 1,746` (`-44.8%`) | `395 → 61` (**`-84.6%`**) |
| `dist_5` | `181.13` | **`110.16`** | **`1.64×`** | `40,001` | **`26,729`** | **`-33.2%`** | `99` | `49` | `16` | `0` | `3,457 → 1,891` (`-45.3%`) | `434 → 66` (**`-84.8%`**) |
| `dist_6` | `198.52` | **`118.15`** | **`1.68×`** | `43,294` | **`28,842`** | **`-33.4%`** | `111` | `57` | `18` | `0` | `3,685 → 2,068` (`-43.9%`) | `491 → 71` (**`-85.5%`**) |
| `RC2^10` | `34.66` | `34.43` | `1.01×` | `7,531` | `6,399` | `-15.0%` | `39` | `19` | `4` | `6` | `739 → 639` (`-13.5%`) | `163 → 211` (`+29.4%`) |
| `RC2^20` | `79.10` | `77.00` | `1.03×` | `15,961` | `13,948` | `-12.6%` | `79` | `49` | `4` | `6` | `1,609 → 1,389` (`-13.7%`) | `374 → 490` (`+31.0%`) |
| `RC2^40` | `190.59` | `207.73` | `0.92×` | `33,216` | `33,104` | `-0.3%` | `159` | `108` | `4` | `6` | `3,349 → 3,107` (`-7.2%`) | `811 → 822` (`+1.4%`) |
| `SqAltF0F1(1)` | `45.57` | **`33.13`** | **`1.38×`** | `8,449` | **`5,853`** | **`-30.7%`** | `22` | `12` | `9` | `6` | `723 → 526` (`-27.2%`) | `124 → 84` (`-32.3%`) |
| `SqAltF0F1(2)` | `163.17` | **`117.08`** | **`1.39×`** | `31,449` | **`22,676`** | **`-27.9%`** | `84` | `62` | `31` | `4` | `2,855 → 2,229` (`-21.9%`) | `624 → 470` (`-24.7%`) |
| `SqAltF0F1(3)` | `608.28` | **`451.32`** | **`1.35×`** | `130,293` | **`92,660`** | **`-28.9%`** | `268` | `249` | `81` | `22` | `10,956 → 9,100` (`-16.9%`) | `2,475 → 2,057` (`-16.9%`) |
| `SqAltF0F1(4)` | `3,029.04` | **`2,237.49`** | **`1.35×`** | `665,819` | **`470,981`** | **`-29.3%`** | `881` | `928` | `187` | `59` | `51,600 → 48,449` (`-6.1%`) | `10,140 → 9,437` (`-6.9%`) |
| `SqAltF0F1(5)` | `22,490.85` | **`17,801.76`** | **`1.26×`** | `5,784,578` | **`4,572,483`** | **`-21.0%`** | `4,013` | `3,998` | `405` | `151` | `326,297 → 322,537` (`-1.2%`) | `49,218 → 47,096` (`-4.3%`) |
| `Comm4_Sq(1)` | `432.49` | **`368.79`** | **`1.17×`** | `41,449` | **`28,544`** | **`-31.1%`** | `78` | `52` | `26` | `9` | `3,211 → 2,587` (`-19.4%`) | `844 → 662` (`-21.6%`) |
| `Comm4_Sq(2)` | `4,177.09` | **`3,229.95`** | **`1.29×`** | `949,026` | **`676,691`** | **`-28.7%`** | `1,090` | `1,029` | `249` | `12` | `58,095 → 55,556` (`-4.4%`) | `16,984 → 15,710` (`-7.5%`) |
| `Comm4_Sq(3,10k)` | `1,620.83` | **`1,404.61`** | **`1.15×`** | `478,765` | **`373,976`** | **`-21.9%`** | `686` | `667` | `1,308` | `29` | `21,806 → 19,706` (`-9.6%`) | `1,713 → 178` (**`-89.6%`**) |
| `FC6_4step` | `172.87` | **`139.73`** | **`1.24×`** | `37,779` | **`28,068`** | **`-25.7%`** | `104` | `72` | `4` | `4` | `3,022 → 2,465` (`-18.4%`) | `646 → 508` (`-21.4%`) |
| `FC10_4step` | `286.73` | **`220.96`** | **`1.30×`** | `59,514` | **`44,568`** | **`-25.1%`** | `160` | `121` | `4` | `4` | `4,696 → 3,951` (`-15.9%`) | `922 → 877` (`-4.9%`) |
| `Omega(100k)` | `8,543.73` | `8,948.20` | `0.95×` | `1,033,373` | `966,708` | `-6.5%` | `0` | `0` | `1` | `0` | `0 → 0` | `25 → 25` |
| **33 Non-Omega Sum** | **`42,024.01`** | **`32,639.96`** | **`1.288×`** | **`9,855,959`** | **`7,429,721`** | **`-24.6%`** | `9,504` | `8,782` | `4,496` | `363` | `611,530 → 532,358` (`-12.9%`) | `106,103 → 91,207` (`-14.0%`) |
| **All 34 Total** | **`50,567.75`** | **`41,588.16`** | **`1.216×`** | **`10,889,332`** | **`8,396,429`** | **`-22.9%`** | `9,504` | `8,782` | `4,497` | `363` | `611,530 → 532,358` (`-12.9%`) | `106,128 → 91,232` (`-14.0%`) |

**Key Memory / Slab Highlights in Group D**:
- **`SqAltF0F1(5)` `peak_biglimbs`**: **`528 → 0` (`-100.0%`)** — eliminating `BetaQuery` avoids materializing the `>64`-bit intermediate bitstrings (`max_bit_len: 72 → 67`), eliminating all `BigLimbSlot` allocations!
- **Aggregate `peak_bp` (`BasePtSlot`) across 34 benchmarks**: **`19,458 → 8,312` (`-57.3%`)**.
- **Aggregate v0.4 Fast-Path Telemetry across Group D**: `beta_queries = 0`, `beta_free_skips = 32,433`, `beta_xw_coalesced = 2,064`, `orig_comm_kills = 4,497`, `cut64_ann = 363`, `lead0_beta_hits = 1,587`, `dyad_beta_exits = 68`.
- **Honest trade-off note on `DoubleConj_m(5..8)` & `Omega(100k)`**: On `DoubleConj_m(8)`, `v0.4` reduces L1 steps (`-4.0%`), peak Z-Trie (`-23.0%`), and peak Bits (`-8.4%`) with `bQ = 0`, while GPU wall-clock is `507.24 ms → 544.32 ms` (`0.93×`) because `PairQuery` IO messages rise (`78 → 129`) as `CoalescedO1` reorders boundary attachment on conjugate ladders. On `Omega(100k)` (zero IO messages, pure L0/rope churn), `v0.4` cuts L1 steps by `-6.5%` (`1,033,373 → 966,708`) while GPU wall-clock is `8.54 s → 8.95 s` (`0.95×`) due to `+48 B` kernel stack + `v04_flags` runtime feature-branch dispatch inside the tight `Lam >< App` loop.

---

## 5. Group E: Targeted v0.4 Verification, Ablations, `Tower`, `RackTest` & Real `tests` Corpus

### E1. On-GPU `Cut64` (`L1B`) Soundness Kernel (`k_test_cut64_soundness_gpu`)
- Tested `3,969` pairs across `BShift`, `Lift`, `Rev`, `Cat`, `Pow` Thompson-$F$ ropes directly on RTX 4080 against exact `eval_point_sync`:
  - **`decided_eq = 1,675`, `decided_ne = 2,294`, `mismatches = 0`, `leak_free = true` → PASS**.

### E2. `DoubleConj_m(8)` GPU Ablation (`CoalescedO1` vs Naive Unconditional `[w]X`)

| Variant (`DoubleConj_m(8)`) | GPU Wall-Clock | Exact SM Cycles (`clock64()`) | L1 Steps | Peak Z-Trie | `BetaQuery` | Parity / Leaks |
|---|---:|---:|---:|---:|---:|---|
| `in4in_cuda_v03` Baseline | `507.24 ms` | — | `61,964` | `2,866` | `> 0` | `OK / 0Lk` |
| `v0.4` Naive Unconditional `[w]X` (`V04_MODE_UNCOND`) | `17,239.41 ms` | `42,044,491,309` | `80,515` (`+29.9%`) | `3,987` (`+39.1%`) | `0` | `OK / 0Lk` |
| **`v0.4` `CoalescedO1` (`V04_MODE_SOUND`)** | **`544.32 ms`** | **`1,325,321,144`** | **`59,468` (`-4.0%`)** | **`2,206` (`-23.0%`)** | **`0`** | **`OK / 0Lk`** |
| **`CoalescedO1` vs Naive Unconditional `[w]X`** | **`31.67×` faster** | **`31.72×` fewer cycles** | **`-26.1%`** | **`-44.7%`** | **`0` vs `0`** | **Blowup prevented!** |

### E3. Back-to-Back Paired A/B (`V04_MODE_BASELINE` vs `V04_MODE_SOUND` on RTX 4080)

All 11 paired A/B tests (`Tower1` via `uni.blc` + `towerify.py` compiled in lazy `AllLapp` mode for Y-combinator termination, `AllLapp` non-EAL parity checks, all 4 `RackTest` counterexamples, `AltS1(14)`, and `MinB68(32)`) ran back-to-back with **100% exact BLC parity, `0` leaks, and `BetaQuery = 0`**:

| Benchmark | Mode | `v0.3` GPU ms | `v0.4` GPU ms | Wall / Cycle Spd | `v0.3` $\to$ `v0.4` L1 ($\Delta$) | `bQ` (`v0.3→v0.4`) | `IO` (`v0.3→v0.4`) | `pkZ` (`v0.3→v0.4`) | `oK` / `c64` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `Tower1(I)` | `AllLapp` | `157.45` | **`152.83`** | `1.03× / 1.03×` | `24,189 → 21,780` (`-10.0%`) | `8 → 0` | **`8 → 0`** | **`275 → 0` (`-100%`)** | `507 / 0` |
| `Tower1(K_I)` | `AllLapp` | `2,279.86` | **`2,266.22`** | `1.01× / 1.01×` | `290,043 → 276,777` (`-4.6%`) | `26 → 0` | **`26 → 0`** | **`1,056 → 0` (`-100%`)** | `8,673 / 0` |
| `Tower1(C2C2)` | `AllLapp` | `6,394.08` | **`6,341.88`** | `1.01× / 1.01×` | `790,177 → 760,049` (`-3.8%`) | `59 → 0` | **`59 → 0`** | **`2,345 → 116` (`-95.1%`)** | `22,456 / 0` |
| `SqAlt1_LApp` | `AllLapp` | `242.32` | **`223.16`** | `1.09× / 1.08×` | `38,135 → 33,275` (`-12.7%`) | `8 → 0` | `82 → 61` | `1,060 → 529` (`-50.1%`) | `51 / 3` |
| `MinB68_4_LApp` | `AllLapp` | `509.53` | **`499.72`** | `1.02× / 1.02×` | `90,141 → 85,160` (`-5.5%`) | `16 → 0` | **`19 → 0`** | **`650 → 4` (`-99.4%`)** | `122 / 16` |
| `DRD_abelian` | `AllApp` | `3.25` | `3.49` | `0.93× / 0.93×` | `562 → 540` (`-3.9%`) | `0 → 0` | `0 → 0` | `8 → 8` | `4 / 0` |
| `M0_dir_cex` | `AllApp` | `7.16` | `7.49` | `0.96× / 0.96×` | `1,200 → 1,190` (`-0.8%`) | `0 → 0` | `0 → 0` | `20 → 20` | `3 / 0` |
| `C2_C2_C2` | `AllApp` | `4.21` | `3.77` | `1.12× / 1.17×` | `624 → 615` (`-1.4%`) | `0 → 0` | `0 → 0` | `11 → 11` | `5 / 0` |
| `SelfApp_Dup` | `AllApp` | `1.61` | `1.25` | `1.29× / 1.28×` | `190 → 189` (`-0.5%`) | `0 → 0` | `0 → 0` | `0 → 0` | `1 / 0` |
| **`AltS1(14)`** | `AllApp` | `3,788.82` | **`2,583.10`** | **`1.47× / 1.47×`** | `642,933 → 442,260` (**`-31.2%`**) | **`114 → 0`** | `387 → 297` | `37,589 → 21,373` (**`-43.1%`**) | `120 / 6` |
| **`MinB68(32)`** | `AllApp` | `839.49` | **`165.67`** | **`5.07× / 5.07×`** | `216,954 → 36,178` (**`-83.3%`**) | **`43 → 0`** | `80 → 34` | `28,945 → 3,034` (**`-89.5%`**) | `188 / 0` |

### E4. Real Strong-Reduction Non-EAL `tests` BLC Corpus on RTX 4080 (`538/538` Terms)

All non-trivial terms from the strong-reduction `tests` BLC corpus with source BLC $\le 2{,}000$ bits and $\le 1{,}000$ AST nodes halting within 5,000 commits on `MachineCaps::compact()` (`538` real non-EAL terms) were executed back-to-back in both `v0.3` baseline and `v0.4` sound modes directly on RTX 4080:

- **Exact BLC Normal-Form Parity**: **`538/538` (100.0%)**, **`0` slab leaks** across all 8 slabs
- **GPU Wall-Clock / SM Cycles**: `2,147.10 ms` (`5.108B` cyc) $\to$ **`1,919.67 ms`** (`4.556B` cyc) = **`1.118×` wall / `1.121×` SM-cycle speedup**
- **L1 Steps**: `386,680` $\to$ **`305,293`** (**`-21.0%`**)
- **`BetaQuery`**: `283` $\to$ **`0`** (**`-100.0%`**)
- **Total Layer-1 IO Messages**: `362` $\to$ **`51`** (**`-85.9%`**)
- **Fast-Path Hits**: `orig_comm_kills = 358`, `cut64_hits = 62`

---

## 6. Environmental Note & Reproducibility

- Earlier runs during the session observed transient external host GPU utilization (`75–100%`, P4/P2 clocks `735–1140 MHz`) causing 10×–54× wall-clock inflation on identical kernels. All head-to-head wall-clock and SM-cycle timings reported in Sections 1–5 were collected in a clean, idle back-to-back session (`P0 2415–2445 MHz`, `53.4 W`, `74–75°C`).
- To rebuild and re-run [`engines/in4in_cuda_v04/`](../engines/in4in_cuda_v04/) cleanly from scratch (emitting `engines/in4in_cuda_v04/build/rtx4080_v04_results.json`):
  ```powershell
  .\engines\in4in_cuda_v04\build_and_run.ps1
  ```
