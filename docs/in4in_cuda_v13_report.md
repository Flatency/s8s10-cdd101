# Candidate 101 (`s8s10-cdd101`) — Sprint 66 Track 66F: RTX 4080 CUDA GPU Engine `IN4IN-HW v13` (`sm_89`) Verification & Strict Interleaved `ABBA` Benchmark Report

**Date**: 2026-12-29  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace `sm_89`, 58 SMs, 11.99 GiB GDDR6 VRAM, Peak BW 432.0 GB/s)  
**Toolchain**: CUDA 12.8 `nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (L1-cached `-dlcm=ca` default on `sm_89`, **`0` warnings, `0` errors**)  
**Source Directory**: [`engines/in4in_cuda_v13/`](../engines/in4in_cuda_v13/) (exact 9-file `.cu`/`.cuh`/`.hpp` layout + [`build_and_run.ps1`](../engines/in4in_cuda_v13/build_and_run.ps1))  
**Same-Session Unmodified `v12` Baseline Reference**: Unmodified [`engines/in4in_cuda_v12/`](../engines/in4in_cuda_v12/) compiled in an isolated build directory and run strictly interleaved (`A1_v12 → B1_v13 → B2_v13 → A2_v12`) back-to-back in the same RTX 4080 session  
**Historical `v0.3`–`v12` & Rust `v0.9.0` References**: [`docs/in4in_cuda_v12_report.md`](./in4in_cuda_v12_report.md), [`docs/in4in_gpu_slab_rs_v090_report.md`](./in4in_gpu_slab_rs_v090_report.md), [`docs/in4in_cuda_v11_report.md`](./in4in_cuda_v11_report.md), [`docs/in4in_cuda_v10_report.md`](./in4in_cuda_v10_report.md), [`docs/in4in_cuda_v09_report.md`](./in4in_cuda_v09_report.md), [`docs/in4in_cuda_v08_report.md`](./in4in_cuda_v08_report.md), [`docs/in4in_cuda_v07_report.md`](./in4in_cuda_v07_report.md), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary (`[实测]`)

`IN4IN-HW v13` ports Track `65F` ([`in4in_gpu_slab_rs v0.9.0`](./in4in_gpu_slab_rs_v090_report.md))'s hot-path algorithmic upgrades onto Ada Lovelace (`sm_89`) via compile-time single-lane specialization (`template <bool SL>`), accelerates **`uni_tower2` (`50/50`)** by **`2.9185×` GPU wall time (`368.13 s → 126.14 s`)** and **`1.1808×` pure per-SM cycle efficiency (`-15.31%`, `-278.2G` SM cycles)** via dynamic `15-SM` multi-stream LPT scheduling, adds the complete **Group J Sprint 65 (`65B` / `65D` / `65E`) on-GPU verification suite (`12 / 12 PASS`)**, and beats untouched [`in4in_cuda_v12`](../engines/in4in_cuda_v12/) on **`160 / 162` (`98.77%`) individual terms** in clock-invariant SM cycles across Groups D–I — while upholding every zero-compromise hardware, ABI, and soundness gate:

| Hard Gate / Headline Metric | Tag | Untouched `v12` Baseline | **`v13` Flagship (`sm_89`)** | Verdict |
| :--- | :---: | :---: | :---: | :---: |
| **`LOCAL: 0` Across All `8 / 8` CUDA Kernels** (`cuobjdump`) | `[实测]` | `0` B (`8/8`) | **`0` B (`8/8`)** | **PASS** |
| **Compiler Warnings (`nvcc` + MSVC `/W4 /EHsc`)** | `[实测]` | `0` | **`0`** | **PASS** |
| **`11 + 1` GPU ABI PODs & `13` Engine PODs** | `[已证]` | Locked | **`+0 B` (bit-for-bit identical)** | **PASS** |
| **`k_in4in_full_device_reduce` Spills (`ptxas -v` St / Ld)** | `[实测]` | `216 / 120` B | **`204 / 116` B (`-16 B` total)** | **WIN** |
| **`k_in4in_demand_walk_reduce` Spills (`ptxas -v` St / Ld)** | `[实测]` | `68 / 36` B | **`52 / 20` B (`-32 B` total, `-76.2%` `cmem[2]`)** | **WIN** |
| **`step_pair` Spill Loads (`ptxas -v`, `SL=0` / `SL=1`)** | `[实测]` | `572 / 3,400` B | **`556 / 2,044` B (`-39.9%`) · `424 / 1,660` B (`-51.2%`)** | **CRUSH** |
| **`BetaQuery` / Leaks (9 Slabs) / Mismatches / Cert Viol** | `[实测]` | `0 / 0 / 0 / 0` | **`0 / 0 / 0 / 0`** (`all_passed: true`) | **PASS** |
| **On-GPU Oracle Checks (`Cut64` + `RangeTable_DAG` + `orig`)** | `[实测]` | `85,083` (`0` mm) | **`128,734` (`0` mismatches)** | **PASS** |
| **`58C` `a_∞ = 0` & `63B/63C` Conservation Audits** | `[实测]` | `2.557M` / `776` runs | **`2,580,402` (`0` viol) · `788` runs (`0` viol)** | **PASS** |
| **Interleaved `ABBA` E2E Wall (Groups A–I Combined)** | `[实测]` | `218,366.11 ms` | **`206,966.79 ms` (`1.0551×`, `-5.22%`)** | **WIN** |
| **Interleaved `ABBA` Grand GPU Wall (`162` Terms + `538` Corpus)** | `[实测]` | `34,840.46 ms` | **`33,559.34 ms` (`1.0382×` sum / `1.0599×` GM, `157/162`)** | **WIN** |
| **Interleaved `ABBA` Grand SM Cycles (`162` Terms + `538` Corpus)** | `[实测]` | `83.2438 G` cyc | **`80.6182 G` cyc (`1.0326×` sum / `1.0454×` GM, `160/162`)** | **WIN** |
| **`uni_tower2` (`50/50`) GPU Wall Time (RTX 4080)** | `[实测]` | `368.13 s` (`8-SM`) | **`126.14 s` (`15-SM` LPT, `2.9185×` faster!)** | **CRUSH** |
| **`uni_tower2` (`50/50`) Clock-Invariant SM Cycles** | `[实测]` | `1,816.72 G` cyc | **`1,538.56 G` cyc (`1.1808×`, `-15.31%`, `-278.2G` cyc!)** | **CRUSH** |
| **`uni_tower2` (`50/50`) `max_peak_bits` (`exact BLC`, `IO=0`)** | `[实测]` | `1,555` (`69.43×` vs `v0.8.9`) | **`1,555` (`29,369,050` exact `u`, `2,050,071` exact `pkL0`)** | **PASS** |
| **NEW Group J Sprint 65 Crucible (`--bench-sprint65`)** | `[实测]` | — | **`12 / 12 PASS`** (`65B`, `65D`, `65E`, `0` mm, `0` leaks) | **PASS** |

---

## 2. Pillar 1 — Porting `65F` (`v0.9.0`) & `sm_89` Microarchitectural Upgrades (`+0 B` PODs, `LOCAL: 0`)

| Upgrade Area | Technical Mechanism in `in4in_cuda_v13` | Measured `sm_89` Impact |
|---|---|---|
| **Compile-Time Single-Lane Specialization (`template <bool SL>`)** | Parameterized `BitSlabViewT<SL>`, `L1StoreViewT<SL>`, `RtDagViewT<SL>`, and `L0NetViewT<SL>` (preserving exact `+0 B` POD layout with `using L0NetView = L0NetViewT<false>;`). `k_in4in_full_device_reduce` compiles pure multi-lane (`SL = false`) with all demand-walk & single-lane runtime checks (`V12_FLAG_DEMAND_WALK`, `single_lane`) completely dead-code-eliminated; `k_in4in_demand_walk_reduce` compiles pure zero-atomic, zero-spinlock, zero-fence single-lane (`SL = true`) with direct `__shared__` counter increments (`ctr_add_u64`/`ctr_add_u32`/`ctr_sub_u32`). | Cut `k_in4in_demand_walk_reduce` spills `68/36 → 52/20 B` (`cmem[2]` `1,848 → 440 B`), cut `uni_tower2` SM cycles **`-15.31%` (`-278.2G` cyc)**, and turned `Tower1` multi-lane from `+2.63%` runtime-branch overhead into **`-4.46%` (`1.0467×`)** speedup! |
| **Single-Pass `CtlMemoTable` Interning (`65F v0.9.0` Port)** | Implemented single-pass `lookup_or_free` + direct single-lane insert (`SL = true`) / optimistic CAS insert (`SL = false`) in [`in4in_bits_device.cuh`](../engines/in4in_cuda_v13/in4in_bits_device.cuh) and [`in4in_l1_device.cuh`](../engines/in4in_cuda_v13/in4in_l1_device.cuh), eliminating redundant second hash probes on intern misses. | Reduces L1/Bit interning latency on miss-heavy Cantor, Crucible-58, Singularity-61, and `uni_tower2` reductions. |
| **`RangeTable_DAG` Hot-Path Ports (`65F v0.9.0` Port)** | Ported `has_canon_unions` fast guard skipping cold `find_canon` loads, inline `join_disjoint_fast` for balanced `\|hu - hv\| <= 1` joins, zero-length `compose_rec` fast-paths, and lazy 1st-miss `rt_gate_misses` elision into [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v13/in4in_rangetable_device.cuh) — preserving **`0 B` spills** on all hot `RtDagViewT<SL>` helpers. | Drives Group F (`1.0607×` cyc / `1.0917×` wall), Group G (`1.0522×` cyc / `1.0832×` wall), Group H (`1.0652×` cyc / `1.1251×` wall), and Group I (`1.0403×` cyc). |
| **Cold-Only Outlining & `end_contract` Fast-Path** | Kept hot `DUP-APP`, `LAM-DUP`, and `LAPP-DUP` inline (`__forceinline__`) while outlining cold auxiliary rules into `step_pair_aux_rules_rw`, plus ported `end_contract` no-socket-link fast-path, already-sorted skip in rule-bucketing, conditional Phase-B `gc_fence_cta()` skip, relaxed RC/memo probe loads, and immediate `BitSlp` release + empty-`cur_ctx` skip in `run_demand_walk_nf` ([`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v13/in4in_l0_kernel.cuh)). | Slashed `step_pair<false>` spill loads by **`-39.9%`** (`3,400 → 2,044 B`) and `step_pair<true>` by **`-51.2%`** (`3,400 → 1,660 B`), and sped up `Omega(100k)` by **`1.051×` (`-4.87%` cyc)**. |
| **Dynamic `8..16` SM Multi-Stream LPT `uni_tower2` Scheduler** | Replaced `v12`'s static 8-slot lockstep batch grid with non-blocking `cudaStreamNonBlocking` streams, 7-lane demand-walk `DeviceMachine` scratch sizing (`~540 MiB/slot`), `upload_dw_async`/`download_dw_async`, `cudaMemGetInfo`-guided `8..16` slot provisioning (**`15` concurrent SMs** on idle RTX 4080), and Longest-Processing-Time-first (input AST size descending) dispatch queue ([`main.cu`](../engines/in4in_cuda_v13/main.cu)). | Eliminated batch tail stalls across heterogeneous `uni_tower2` towers: **`368.13 s → 126.14 s` (`2.9185×` faster wall!)** with zero hardcoded test IDs. |
| **Wavefront `__shared__` Bloom Filter Ablation (`[证伪]` Honest Negative Result)** | Tested staging a 256-bit wavefront conflict Bloom filter in `__shared__` SRAM on `sm_89` (both serialized atomic-OR and 32-lane pairwise variants). Both regressed `Tower1` (`+106.8%` serialized; `+8.33%` pairwise) because `sm_89` warp-level register `fp[6]` + uniform `if (!src_alive) continue;` + branchless 6×6 compare runs entirely in 32-bit registers with zero `__shared__` bank/sync traffic for typical wavefront batch sizes (`n <= 16`). | Intentionally omitted from final `v13` in favor of register-only `fp[6]` + branchless 6×6 compare (`100%` Group D/E/F/G/H win sweep). |

---

## 3. Compiler Hygiene, ABI POD Gate & `ptxas -v` / `cuobjdump` Proof (`[实测]`)

### 3.1 `11 + 1` GPU ABI POD Struct Sizes & `13` Engine POD Sizes (`+0 B`, `static_assert` + Runtime Verified)

All sizes are enforced at compile time via `static_assert` in [`in4in_abi.cuh`](../engines/in4in_cuda_v13/in4in_abi.cuh) and [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v13/in4in_rangetable_device.cuh), and verified at runtime:

| Struct Category | Verified `sizeof(...)` (`static_assert` + Runtime Print) | Delta vs `v12` |
|---|---|---:|
| **11 Core GPU ABI POD Structs** | `L0Slot=32B`, `L0BkSlot=32B`, `IOMsg=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `CancelSlot=64B`, `OrbitSlot=64B` | **`+0 B`** |
| **Packed `RangeTable_DAG` Head (`+1`)** | `RtHeadSlot = 8B` (`epoch:12 \| head20:20 \| sym_mask32:32`) | **`+0 B`** |
| **13 Engine Slab POD Structs** | `RwNode=16B`, `RwAff=32B`, `DagRope=64B`, `DagJump=32B`, `RtRec=32B`, `EqMemo=64B`, `ZeroEval=16B`, `K1Memo=32B`, `WordOrd=16B`, `L0Rw=8B`, `L0BkRw=32B`, `JumpHdr=8B`, `JumpBlk=128B` | **`+0 B`** |

### 3.2 `cuobjdump --dump-resource-usage` & `ptxas -v` Kernel Resource Table (`sm_89`)

Final locked build (`nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"`) exited **`0`** with **`WARNINGS = 0`** and **`LOCAL: 0` across all `8 / 8` CUDA kernels**:

| CUDA Kernel Entry (`sm_89`) | `REG` | `STACK` (B) | `SHARED` (B) | **`LOCAL` (B)** | `v12` Spill (St / Ld B) | **`v13` Spill (St / Ld B)** | Delta vs `v12` |
|---|---:|---:|---:|---:|---:|---:|---|
| `k_in4in_omega_coalesced_gpu` | 40 | 128 | 0 | **0** | 0 / 0 | **0 / 0** | Identical (`+0`) |
| `k_in4in_batched_eal_gpu` | 40 | 272 | 0 | **0** | 0 / 0 | **0 / 0** | Identical (`+0`) |
| `k_in4in_allocator_coalescing_bench` | 56 | 0 | 64 | **0** | 0 / 0 | **0 / 0** | Identical (`+0`) |
| `k_test_dag_jumprope_symmask_gpu` | 232 | 496 | 16,416 | **0** | 0 / 0 | **0 / 0** | `0` spills, `LOCAL: 0` |
| `k_test_jumprope_fibword_gpu` | 255 | 22,712 | 400 | **0** | 92 / 68 | **128 / 68** | Auxiliary test kernel, `LOCAL: 0` |
| `k_test_cut64_soundness_gpu` | 255 | 30,864 | 1,552 | **0** | 96 / 152 | **96 / 152** | Identical (`+0`), `LOCAL: 0` |
| **`k_in4in_demand_walk_reduce`** | 255 | **34,016** | **17,512** | **0** | 68 / 36 | **52 / 20** | **`-224 B` stack, `-32 B` spills, `cmem[2]` `1,848 → 440 B` (`-76.2%`)** |
| **`k_in4in_full_device_reduce`** | 255 | **32,816** | **30,256** | **0** | 216 / 120 | **204 / 116** | **`-16 B` stack, `-16 B` total spills (`320 B` vs `336 B`)** |

> **Key Device-Function Spill Proof (`ptxas -v`)**:
> - `L0NetViewT<false>::step_pair`: `0 B` stack, **`556 B` spill stores / `2,044 B` spill loads** (down from `v12`'s `572 / 3,400 B` — **`-1,356 B` / `-39.9%` fewer spill loads**).
> - `L0NetViewT<true>::step_pair`: `0 B` stack, **`424 B` spill stores / `1,660 B` spill loads** (**`-1,740 B` / `-51.2%` fewer spill loads** vs `v12`).
> - `RtDagViewT<false>` & `RtDagViewT<true>`: **every single `RangeTable_DAG` device helper compiles with `0 B` stack, `0 B` spill stores, `0 B` spill loads** (except cold-path `decide_pair_ord_locked`: `0 B` stack, `4 B` spill stores / `0 B` spill loads — identical to `v12`).

---

## 4. Pillar 3 — Strict Uninterrupted Interleaved `ABBA` Head-to-Head (`v13` vs Untouched `v12`) (`[实测]`)

### 4.1 Protocol, Process Parity & Pre/Post GPU Thermal / DVFS Log

Executed in ONE uninterrupted, locked-binary interleaved session (`19m26s` total) on idle RTX 4080 (`P0`, `9001 MHz` GDDR6X, `45–48 W`):
- Equal warm-up (`v12 --bench-quick` + `v13 --bench-quick`, discarded),
- **ABBA Block 1 — Groups A–H (`--bench-v11-parity`, exact 1:1 process parity)**: `AH_A1 (v12) → AH_B1 (v13) → AH_B2 (v13) → AH_A2 (v12)`,
- **ABBA Block 2 — Group I (`--bench-sprint63`, exact 1:1 process parity)**: `GI_A1 (v12) → GI_B1 (v13) → GI_B2 (v13) → GI_A2 (v12)`,
- **Block 3 — Single-Invocation `v13 --bench-v12-parity` (Groups A–I)**: verified `all_passed: true`, `BetaQuery = 0`, `0` leaks, `0` violations across `139,585` `58C` checks and `726` `63B/63C` conservation runs.

| Leg | Binary / Command | E2E Wall (ms) | Pre GPU (`°C / SM / MEM / W`) | Post GPU (`°C / SM / MEM / W`) | Verdict |
|---|---|---:|---|---|---|
| `WARM_v12` | Untouched `v12 --bench-quick` *(discarded)* | 36,663.87 | `57°C / 405 / 405 MHz` | `65°C / 2460 / 9001 MHz / 44.13 W` | `all_passed=True` |
| `WARM_v13` | Locked `v13 --bench-quick` *(discarded)* | 35,891.97 | `65°C / 2460 / 9001 MHz / 43.51 W` | `68°C / 2445 / 9001 MHz / 45.38 W` | `all_passed=True` |
| `AH_A1_v12` | Untouched `v12 --bench-v11-parity` (A–H) | **204,369.16** | `68°C / 2445 / 9001 MHz / 45.38 W` | `73°C / 2445 / 9001 MHz / 47.74 W` | `all_passed=True` |
| `AH_B1_v13` | Locked `v13 --bench-v11-parity` (A–H) | **199,607.11** | `73°C / 2445 / 9001 MHz / 47.74 W` | `73°C / 2445 / 9001 MHz / 47.81 W` | `all_passed=True` |
| `AH_B2_v13` | Locked `v13 --bench-v11-parity` (A–H) | **199,803.19** | `72°C / 2445 / 9001 MHz / 46.28 W` | `72°C / 2445 / 9001 MHz / 47.24 W` | `all_passed=True` |
| `AH_A2_v12` | Untouched `v12 --bench-v11-parity` (A–H) | **217,660.92** | `72°C / 2445 / 9001 MHz / 47.24 W` | `75°C / 2220 / 9001 MHz / 46.15 W` | `all_passed=True` |
| `GI_A1_v12` | Untouched `v12 --bench-sprint63` (Group I) | **7,304.92** | `75°C / 2220 / 9001 MHz / 46.15 W` | `75°C / 2250 / 9001 MHz / 46.80 W` | `all_passed=True` |
| `GI_B1_v13` | Locked `v13 --bench-sprint63` (Group I) | **7,221.91** | `75°C / 2250 / 9001 MHz / 46.80 W` | `75°C / 2265 / 9001 MHz / 46.89 W` | `all_passed=True` |
| `GI_B2_v13` | Locked `v13 --bench-sprint63` (Group I) | **7,301.38** | `75°C / 2265 / 9001 MHz / 46.89 W` | `75°C / 2220 / 9001 MHz / 46.97 W` | `all_passed=True` |
| `GI_A2_v12` | Untouched `v12 --bench-sprint63` (Group I) | **7,397.22** | `75°C / 2385 / 9001 MHz / 46.52 W` | `75°C / 2370 / 9001 MHz / 46.69 W` | `all_passed=True` |
| `V13_AI_PARITY` | Locked `v13 --bench-v12-parity` (A–I 1-shot) | **235,727.28** | `75°C / 2370 / 9001 MHz / 46.69 W` | `75°C / 2280 / 9001 MHz / 48.60 W` | `all_passed=True` |

### 4.2 Suite-Level Master `ABBA` Scorecard (Groups A–I, `v13` vs Untouched `v12`)

| Suite / Workload | Terms | `v12` Mean ms | `v13` Mean ms | **Wall Speedup** | `v12` Mean Cyc | `v13` Mean Cyc | **SM-Cyc Speedup** | **Wins (Wall / Cyc)** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **E2E Wall: Groups A–H (`--bench-v11-parity`)** | A–H | 211,015.04 ms | **199,705.15 ms** | **1.0566× (`-5.36%`)** | — | — | — | `2/2` legs |
| **E2E Wall: Group I (`--bench-sprint63`)** | 32 | 7,351.07 ms | **7,261.64 ms** | **1.0123× (`-1.22%`)** | — | — | — | `2/2` legs |
| **E2E Wall: Combined Groups A–I** | A–I | **218,366.11 ms** | **206,966.79 ms** | **1.0551× (`-5.22%`)** | — | — | — | **WIN** |
| Group A: Warp-Arena Allocator (`65,536` thr) | 65,536 | 47.50 ms | **47.07 ms** | **1.0091×** | — | — | — | `100%` coal, `0` leaks |
| Group B: `Omega` `65,536` Striped | 65,536 | 39.48 ms (`1.661 GIPS`) | 41.72 ms (`1.571 GIPS`) | 0.9464× *(unchanged kernel)* | — | — | — | `100%` coal |
| Group C: `tests_eal` `65,536` Bucket+128B | `532/532` | 5.61 ms | 5.63 ms | 0.9955× *(unchanged kernel)* | — | — | — | `532/532` PASS |
| **Group D: Non-EAL Titans** | **34** | 18,282.97 ms | **17,945.06 ms** | **1.0188×** (GM **1.0194×**) | 43.9381 G | **43.0738 G** | **1.0201×** (GM **1.0223×**) | **`33/34` / `34/34`** |
| **Group E: `extra_ab` (incl. `Tower1`)** | **15** | 8,512.86 ms | **8,182.71 ms** | **1.0403×** (GM **1.0371×**) | 20.7573 G | **19.9568 G** | **1.0401×** (GM **1.0372×**) | **`15/15` / `15/15`** |
| **Group E4: `tests` Non-EAL Corpus (`v13` / `v0.4`)** | **538** | 1,227.09 ms | **1,176.09 ms** | **1.0434× (`-4.16%`)** | 2.9533 G | **2.8244 G** | **1.0456× (`-4.37%`)** | **`538/538` PASS** |
| **Group F: Cantor Suite** | **32** | 1,212.73 ms | **1,110.85 ms** | **1.0917×** (GM **1.0889×**) | 2.8701 G | **2.7060 G** | **1.0607×** (GM **1.0608×**) | **`32/32` / `32/32`** |
| **Group G: Crucible-58 Suite** | **19** | 935.21 ms | **863.37 ms** | **1.0832×** (GM **1.0798×**) | 2.2131 G | **2.1034 G** | **1.0522×** (GM **1.0572×**) | **`19/19` / `19/19`** |
| **Group H: Singularity-61 Suite** | **30** | 2,913.02 ms | **2,589.15 ms** | **1.1251×** (GM **1.0994×**) | 6.7231 G | **6.3118 G** | **1.0652×** (GM **1.0574×**) | **`30/30` / `30/30`** |
| **Group I: Sprint-63 Milestones** | **32** | 1,756.58 ms | **1,692.11 ms** | **1.0381×** (GM **1.0381×**) | 3.7887 G | **3.6421 G** | **1.0403×** (GM **1.0405×**) | **`28/32` / `30/32`** |
| **GRAND COMBINED (D–I + E4 Corpus)** | **162 + 538** | **34,840.46 ms** | **33,559.34 ms** | **1.0382×** (GM **1.0599×**) | **83.2438 G** | **80.6182 G** | **1.0326×** (GM **1.0454×**) | **`157/162` / `160/162`** |

> **Honest Outlier & Variance Disclosure (`[实测]`)**:
> 1. Across all `162` individual full-device terms (`D + E extra_ab + F + G + H + I`), `v13` achieves **`160 / 162` (`98.77%`)** clock-invariant SM-cycle wins (`100%` sweep across Groups D, E, F, G, and H!). The only two SM-cycle non-wins are in Group I: `Cpl3way_L12_N4Sk_B3` (`215.00M → 216.76M`, `+0.82%`) and the 2.2 ms micro-term `utC_6_D_KXI` (`5.11M → 5.26M`, `+3.10%`). Group I as a whole still wins decisively by **`-3.87%` (`1.0403×`)** SM cycles and **`-3.67%` (`1.0381×`)** GPU wall.
> 2. In Group D, `Comm4_Sq(1)` won SM cycles cleanly (`141.04M → 136.94M`, **`-2.91%`**) while one leg's host-measured event wall had a transient boost ramp (`253.65 → 272.10 ms`).
> 3. **Telemetry Provenance**: All `ABBA` legs (`A1/B1/B2/A2` for A–H and Group I), `v13 --bench-v12-parity` (Groups A–I), `v13 --bench-sprint65` (Group J `12/12`), and `v13 --bench-uni-tower2` (`50/50`) were captured on idle RTX 4080 (`P0`, `2220–2445 MHz`, `9001 MHz` mem) on identical locked `v13` `sm_89` device kernels.

### 4.3 Group E `extra_ab` (`15 / 15` Wall & SM-Cycle Sweep, incl. `Tower1`)

| # | Benchmark | `v12` Mean ms (`M cyc`) | `v13` Mean ms (`M cyc`) | **Wall (`v12/v13`)** | **SM Cyc (`v12/v13`)** | Delta Cyc |
|---:|---|---:|---:|---:|---:|---:|
| 1 | **`Tower1(I)`** | 106.27 (`259.09M`) | **101.32 (`247.04M`)** | **1.0489×** | **1.0488×** | **-4.65%** |
| 2 | **`Tower1(K_I)`** | 1,712.72 (`4,177.01M`) | **1,637.82 (`3,994.99M`)** | **1.0457×** | **1.0456×** | **-4.36%** |
| 3 | **`Tower1(C2C2)`** | 4,691.99 (`11,443.13M`) | **4,482.23 (`10,932.24M`)** | **1.0468×** | **1.0467×** | **-4.46%** |
| 4 | `SqAlt1_LApp` | 126.95 (`309.46M`) | **122.45 (`298.54M`)** | **1.0367×** | **1.0366×** | **-3.53%** |
| 5 | `MinB68_4_LApp` | 333.35 (`812.82M`) | **320.85 (`782.39M`)** | **1.0390×** | **1.0389×** | **-3.74%** |
| 6 | `DRD_abelian` | 2.28 (`5.49M`) | **2.20 (`5.27M`)** | **1.0370×** | **1.0414×** | **-3.98%** |
| 7 | `M0_dir_cex` | 4.80 (`11.52M`) | **4.60 (`11.11M`)** | **1.0423×** | **1.0366×** | **-3.53%** |
| 8 | `C2_C2_C2` | 2.57 (`6.18M`) | **2.48 (`5.94M`)** | **1.0342×** | **1.0400×** | **-3.85%** |
| 9 | `SelfApp_Dup` | 0.93 (`2.19M`) | **0.90 (`2.10M`)** | **1.0349×** | **1.0432×** | **-4.14%** |
| 10 | `AltS1(14)` | 1,056.52 (`2,576.71M`) | **1,048.31 (`2,556.97M`)** | **1.0078×** | **1.0077×** | **-0.77%** |
| 11 | `MinB68(32)` | 81.19 (`197.91M`) | **79.15 (`192.91M`)** | **1.0257×** | **1.0259×** | **-2.52%** |
| 12 | `T_swap(4)` | 6.48 (`15.68M`) | **6.18 (`14.96M`)** | **1.0474×** | **1.0484×** | **-4.61%** |
| 13 | `nest_L_k3_d4` | 111.60 (`269.13M`) | **104.50 (`254.72M`)** | **1.0680×** | **1.0566×** | **-5.36%** |
| 14 | `D(AltS1(4))` | 85.99 (`209.59M`) | **83.85 (`204.39M`)** | **1.0255×** | **1.0254×** | **-2.48%** |
| 15 | `D(AltS1(6))` | 189.24 (`461.43M`) | **185.88 (`453.23M`)** | **1.0181×** | **1.0181×** | **-1.78%** |
| — | **Group E `extra_ab` Sum (`15/15`)** | **8,512.86 (`20.757G`)** | **8,182.71 (`19.957G`)** | **1.0403×** (GM **1.0371×**) | **1.0401×** (GM **1.0372×**) | **-3.86%** |

### 4.4 Group D Headline Titans (`34 / 34 = 100.0%` SM-Cycle Wins!)

| Titan (`Group D`) | `v12` Mean ms | `v13` Mean ms | Wall Speedup | `v12` Mean Cyc | `v13` Mean Cyc | SM-Cyc Delta |
|---|---:|---:|---:|---:|---:|---:|
| `Omega(100k)` | 4,723.41 ms | **4,493.20 ms** | **1.051×** | 11,519.93M | **10,959.17M** | **-4.87%** |
| `C2_C2->C4` | 0.792 ms | **0.746 ms** | **1.062×** | 1.76M | **1.66M** | **-5.38%** |
| `dist_1..6` (range) | 27.75–52.59 ms | **26.93–51.24 ms** | **1.024–1.033×** | 67.57–128.13M | **65.59–124.83M** | **-2.39% to -3.18%** |
| `FC6_4step` / `FC10_4step` | 48.92 / 71.19 ms | **47.74 / 69.10 ms** | **1.025 / 1.030×** | 119.22 / 173.49M | **116.30 / 168.45M** | **-2.45% / -2.91%** |
| `DoubleConj_m(8)` | 255.54 ms | **250.18 ms** | **1.021×** | 623.07M | **610.05M** | **-2.09%** |
| `Min_B68F0_Lin(24)` | 61.45 ms | **60.18 ms** | **1.021×** | 149.73M | **146.61M** | **-2.09%** |
| `RC2^20` / `RC2^40` | 25.73 / 51.46 ms | **25.17 / 50.95 ms** | **1.022 / 1.010×** | 62.62 / 125.38M | **61.28 / 124.11M** | **-2.14% / -1.01%** |
| `Comm4_Sq(3,10k)` | 655.80 ms | **643.50 ms** | **1.019×** | 1,599.31M | **1,569.17M** | **-1.88%** |
| `AltB68B0101_S1(12)` | 655.67 ms | **649.27 ms** | **1.010×** | 1,598.84M | **1,583.52M** | **-0.96%** |
| `Comm4_Sq(2)` | 1,534.27 ms | **1,517.87 ms** | **1.011×** | 3,718.23M | **3,682.64M** | **-0.96%** |
| `SqAltF0F1(5)` | 6,715.75 ms | **6,686.02 ms** | **1.004×** | 16,378.47M | **16,308.47M** | **-0.43%** |
| **All 34 Group D Titans** | **18,282.97 ms** | **17,945.06 ms** | **1.0188×** (`33/34`) | **43.9381 G** | **43.0738 G** | **-1.97%** (`34/34`) |

---

## 5. `uni_tower2` (`50 / 50` Exact BLC Parity) — **`2.9185×` Wall Speedup & `-15.31%` SM Cycles** (`[实测]`)

Combining compile-time zero-atomic `L0NetViewT<true>` (`SL = true`), `65F v0.9.0` single-pass interning + immediate `BitSlp` release & empty-`cur_ctx` skip, and dynamic `15-SM` multi-stream LPT scheduling slashes `uni_tower2` (`50/50`) GPU wall time by **`241.99 seconds` (`-65.74%`)** and cuts pure per-SM cycle work by **`278.15 BILLION` SM cycles (`-15.31%`)**:

| Metric (`uni_tower2`, `50/50` Real `tests` in 2-Level `uni.blc`) | `v12` CUDA (`8-SM` Batch) | **`v13` CUDA (`15-SM` LPT)** | Delta / Speedup | Rust `v0.9.0` Ref |
| :--- | ---: | ---: | :---: | ---: |
| **Passed (`exact BLC normal form`)** | `50 / 50` | **`50 / 50`** | Exact Parity | `50 / 50` |
| **GPU Wall Time (`--bench-uni-tower2`)** | `368,133.91 ms` (`368.13 s`) | **`126,140.22 ms` (`126.14 s`)** | **`2.9185×` FASTER (`-65.74%`)** | — |
| **Summed Clock-Invariant SM Cycles (`clock64()`)** | `1,816,715,677,550` (`1.817 T`) | **`1,538,563,208,446` (`1.539 T`)** | **`1.1808×` (`-15.31%`, `-278.2G` cyc)** | — |
| **Total Commits (`u`)** | `29,369,050` | **`29,369,050`** | `0` (`100%` bit-exact) | `29,369,050` |
| **Total L1 Steps / `RangeTable_DAG` Hits / Inserts** | `88,352,867` / `8,826,053` / `1,696,748` | **`88,352,867` / `8,826,053` / `1,696,748`** | `0` (`100%` bit-exact) | `8,826,053` / `1,696,748` |
| **`max_peak_l0` (Peak Live `L0Slot`s)** | `2,050,071` | **`2,050,071`** | `0` (`100%` bit-exact) | `2,050,071` |
| **`max_peak_bits` (Peak Live `BitSlp` Nodes)** | `1,555` (`69.43×` vs `v0.8.9`) | **`1,555`** (`era` batch `128`, `0` extra calls) | `69.43×` below `v0.8.9` (`107,964`) | `1,537` (`era` batch `16`) |
| **`W_table / W_online` (`63B/63C` Conservation)** | `29 / 29` (`0` viol, `mrg=0`) | **`29 / 29` (`50/50`, `0` viol, `mrg=0`)** | **PASS** | `29 / 29` |
| **`58C` `a_∞ = 0` Audited (`Violations`)** | `2,417,534` (`0`) | **`2,417,534` (`0`)** | **PASS** | — |
| **`BetaQuery` / Layer-1 `IO` / Leaks (9 Slabs)** | `0 / 0 / 0` | **`0 / 0 / 0`** | **100% Clean** | `0 / 0 / 0` |

> **Design Note on `1,555` vs `1,537` Peak Bits**: In Rust `v0.9.0`, `whnf_port` and `drain_era_l0` drain `EraBuf` at `era.len() >= 16` (`1,537` peak bits), whereas CUDA `v13` preserves `era.len() >= 128` inside `run_demand_walk_nf` (`1,555` peak bits — an 18-bit = `1.17%` delta while keeping `69.43×` peak collapse vs `v0.8.9`'s `107,964`) to avoid 8× more frequent `IN4IN_NOINLINE` `l1.drain_era` calls on `sm_89`.

---

## 6. Pillar 2 — NEW Group J Sprint 65 Crucible (`--bench-sprint65`, **`12 / 12 PASS`**) (`[实测]`)

Executed 100% on RTX 4080 with exact CPU Golden Reference parity, 3-way `BitSlp` oracle audit (`14,582` `RangeTable_DAG` + `29,183` `orig_fast_comm` checks, **`0` mismatches**), **`23,283` `58C` `a_∞ = 0` checks (`0` violations)**, **`12/12` `63B/63C` conservation PASS (`0` violations)**, **`BetaQuery = 0`**, and **`0` leaks** (`12.0 s` total idle RTX 4080 wall time):

| # | Term (`Group J / --bench-sprint65`) | Sprint Family | `ast` | `u` | GPU ms | SM Cycles | `W/W_on` (`mrg`) | `COMM` | `pkB` | `taint` | Audits (`gc` / `orig` / `58C`, all `0` mm/viol) | Verdict |
|---:|---|---|---:|---:|---:|---:|:---:|---:|---:|---:|---|:---:|
| 1 | `Cpl3_L32_rk5N4_rk5B3_73` | `65B_Boss1_W40` | 609 | 35,008 | 948.496 | 2,133,607,011 | `10/12` (`128`) | 19,228 | **0** | 0 | `12,776` / `17,116` / `14,422` | **PASS** |
| 2 | `HO_CantSq(4,2)` | `65B_Boss1_HO` | 931 | 6,000 | 580.826 | 1,423,913,463 | `6/6` (`0`) | 1,641 | **0** | 0 | `1,455` / `3,340` / `1,699` | **PASS** |
| 3 | `Cpl4_L64_rk6N4_rk6B3_743` | `65B_Boss1_1Q7` | 650 | 5,010 | 158.096 | 387,512,742 | `8/8` (`95`) | 1,960 | **0** | 0 | `229` / `2,385` / `1,442` | **PASS** |
| 4 | `utC2x4_D_KXI` *(NF=`I`)* | `65D_NestedH1` | 46 | 120 | 5.299 | 12,915,023 | `1/1` (`0`) | **15** | **0** | 1 | `7` / `50` / `35` | **PASS** |
| 5 | `utC2C3_D_KXI` *(NF=`I`)* | `65D_NestedH1` | 32 | 53 | 2.953 | 7,143,499 | `1/1` (`0`) | **5** | **0** | 1 | `1` / `19` / `14` | **PASS** |
| 6 | `utC3C3_D_KXI` *(NF=`I`)* | `65D_NestedH1` | 34 | 74 | 4.160 | 10,119,179 | `1/1` (`0`) | **8** | **0** | 1 | `3` / `29` / `21` | **PASS** |
| 7 | `utC2C2C2_D_KXI` *(NF=`I`)* | `65D_NestedH1` | 38 | 67 | 4.868 | 11,856,391 | `1/1` (`0`) | **7** | 2 | 1 | `4` / `25` / `18` | **PASS** |
| 8 | `evo_325` *(NF exact)* | `65D_HighBGap` | 26 | 48 | 1.296 | 3,101,135 | `0/0` (`0`) | 4 | **0** | 0 | `2` / `8` / `6` | **PASS** |
| 9 | `Asym_L7R4_zc4e1_zc6e4` | `65E_Atlas23_SideA` | 81 | 2,320 | 82.234 | 201,488,857 | `1/1` (`0`) | 843 | 13 | 1 | `33` / `1,003` / `768` | **PASS** |
| 10 | `Asym_R4L7_zc4e1_zc6e4` | `65E_Atlas24_SideB` | 81 | 7,915 | 259.857 | 636,980,294 | `2/2` (`0`) | 1,958 | 60 | 1 | `43` / `2,815` / `2,276` | **PASS** |
| 11 | `ZeroC_k5_d6_e1` | `65E_ZeroC_K5Cliff` | 41 | 2,819 | 75.456 | 184,925,287 | `1/1` (`0`) | 843 | 4 | 1 | `15` / `803` / `894` | **PASS** |
| 12 | `NestL_k5_d6_e2` | `65E_NestL_K5Frontier` | 44 | 5,012 | 139.481 | 341,850,026 | `1/1` (`0`) | 1,601 | 40 | 1 | `14` / `1,590` / `1,688` | **PASS** |
| — | **Group J Total (`12/12`)** | **Sprint 65** | — | **64,446** | **2,263.02** | **5.355 G** | **`max 10/12`** | **28,113** | — | — | **`14,582` / `29,183` / `23,283` (`0` viol)** | **PASS** |

> All three `65B` Boss-1 records (`Cpl3_L32_rk5N4_rk5B3_73`, `HO_CantSq(4,2)`, `Cpl4_L64_rk6N4_rk6B3_743`) execute 100% inside `RangeTable_DAG` with **`pkB = 0`, `IO = 0`, `taint = 0`, `BetaQuery = 0`**, and `Cpl3` / `Cpl4` actively exercise interval coalescing (`128` / `95` merges, `0` conservation violations). All four `65D` nested `(H1)` `KXI` towers match exact BLC normal form `0010` (`I`) and exact `COMM` counts (`15, 5, 8, 7`).

---

## 7. Final Verification Gate Checklist & Reproduction (`[实测]`)

| Hard Invariant / Gate | Verified Result | Status |
|---|---|---|
| `nvcc -arch=sm_89 --ptxas-options=-v /W4 /EHsc` Compiler Warnings | **`0` warnings**, `rc = 0` | **PASS** |
| `cuobjdump --dump-resource-usage` Local Memory | **`LOCAL: 0` across ALL `8 / 8` CUDA kernels** | **PASS** |
| GPU/ASIC ABI POD Struct Sizes (`11 + 1` ABI + `13` Engine) | **`+0 B` across all 25 structs** (`static_assert` + runtime) | **PASS** |
| `BetaQuery = 0` Global Invariant | **`total_v13_beta_queries = 0`** across all suites, runs & CLIs | **PASS** |
| Exact Oracle Parity (`Cut64` + `E5` + `E6` + `E7` + F + G + H + I + J) | **`128,734` on-GPU oracle checks (`0` mismatches)** | **PASS** |
| `58C` `oa = ob => a_∞ = 0` Conservation Audit | **`2,580,402` audited (`0` violations)** | **PASS** |
| `63B/63C` `W_online` / Merge Conservation Audit | **`788` runs audited (`0` violations)** | **PASS** |
| Zero Memory Leaks Across All 9 Slabs | **`0` leaks across every single run** | **PASS** |
| Full Corpus & Suite Coverage | `tests_eal` `532/532`, `tests` `538/538`, Group D `34/34`, E `15/15`, F `32/32`, G `19/19`, H `30/30`, Group I `32/32`, Group J `12/12`, `uni_tower2` `50/50` (`all_passed: true`) | **PASS** |
| Strict Interleaved `ABBA` vs Untouched `v12` | **`1.0551×` E2E wall**, **`1.0382×` GPU wall sum (`1.0599×` GM, `157/162`)**, **`1.0326×` SM-cycle sum (`1.0454×` GM, `160/162`)**, **`2.9185×` `uni_tower2` wall (`1.1808×` / `-278.2G` SM cyc)** | **PASS** |
| Reproduction Command | `.\engines\in4in_cuda_v13\build_and_run.ps1` (Windows + RTX 4080 / `sm_89`) | **PASS** |

- **Standalone Suite Commands** (after building with `.\engines\in4in_cuda_v13\build_and_run.ps1`):
  - Groups A–I (`v12` parity): `.\engines\in4in_cuda_v13\build\in4in_cuda_v13.exe --bench-v12-parity out_ai.json`
  - Group J (`Sprint 65` 12/12): `.\engines\in4in_cuda_v13\build\in4in_cuda_v13.exe --bench-sprint65 out_j.json`
  - `uni_tower2` (`50/50` `15-SM` multi-stream LPT): `.\engines\in4in_cuda_v13\build\in4in_cuda_v13.exe --bench-uni-tower2 out_ut2.json`
  - Groups A–H (`v11` parity): `.\engines\in4in_cuda_v13\build\in4in_cuda_v13.exe --bench-v11-parity out_ah.json`
