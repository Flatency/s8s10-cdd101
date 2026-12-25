# Candidate 101 (`s8s10-cdd101`) — Sprint 62 Track 62F: Milestone RTX 4080 CUDA GPU Engine `IN4IN-HW v11` (`sm_89`) Verification & Strict `AB+BA` Benchmark Report

**Date**: 2026-12-25  
**Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (Ada Lovelace, `sm_89`, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW)  
**Toolchain**: CUDA Toolkit `nvcc 12.8` + MSVC 2022 (`cl 19.41`) — `-O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v,-dlcm=cg -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"` (**0 warnings, 0 errors**)  
**Source Directory**: [`engines/in4in_cuda_v11/`](../engines/in4in_cuda_v11/) (exact 9-file `.cu`/`.cuh`/`.hpp` layout + `build_and_run.ps1` + telemetry JSON)  
**Official `v11` Telemetry JSON**: [`engines/in4in_cuda_v11/rtx4080_v11_results.json`](../engines/in4in_cuda_v11/rtx4080_v11_results.json)  
**Same-Session Unmodified `v10` Baseline Reference**: Unmodified [`engines/in4in_cuda_v10/`](../engines/in4in_cuda_v10/) compiled in an isolated build directory and run strictly interleaved (`A1 → B1 → B2 → A2`) back-to-back in the same RTX 4080 session  
**Historical `v0.3`–`v10` References**: [`engines/in4in_cuda_v10/rtx4080_v10_results.json`](../engines/in4in_cuda_v10/rtx4080_v10_results.json), [`docs/in4in_cuda_v10_report.md`](./in4in_cuda_v10_report.md), [`docs/in4in_cuda_v09_report.md`](./in4in_cuda_v09_report.md), [`docs/in4in_cuda_v08_report.md`](./in4in_cuda_v08_report.md), [`docs/in4in_cuda_v07_report.md`](./in4in_cuda_v07_report.md), [`docs/in4in_cuda_v06_report.md`](./in4in_cuda_v06_report.md), [`docs/in4in_cuda_v05_report.md`](./in4in_cuda_v05_report.md), [`docs/in4in_cuda_v04_report.md`](./in4in_cuda_v04_report.md), and [`docs/cuda_full_device_v03_report.md`](./cuda_full_device_v03_report.md)

---

## 1. Executive Summary (`[实测]` RTX 4080)

`IN4IN-HW v11` cleanly upgrades [`in4in_cuda_v10`](../engines/in4in_cuda_v10/) with three surgical GPU engineering & formal-verification milestones while holding **`+0 B` ABI POD growth**, **`0` compiler warnings (`/W4 /EHsc`)**, **`LOCAL: 0` across all `7 / 7` CUDA kernels**, **`+0 B` spill delta** on `k_in4in_full_device_reduce` (`188/180 B`, with `k_test_jumprope_fibword_gpu` spill stores reduced by `-48 B`), and **`BetaQuery = 0` across every single run, corpus, CLI mode, and audit**:

1. **On-GPU `61C` Dual `lift_peel` Fast-Path + `61F` `rt_lookup_zero` & Register-Only `last_run_x` + Split Shallow/Deep `eval_at` & RangeTable-First Dispatch** ([`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v11/in4in_rangetable_device.cuh), [`in4in_l0_kernel.cuh`](../engines/in4in_cuda_v11/in4in_l0_kernel.cuh), [`in4in_l1_device.cuh`](../engines/in4in_cuda_v11/in4in_l1_device.cuh), [`in4in_bits_device.cuh`](../engines/in4in_cuda_v11/in4in_bits_device.cuh)):
   - Ported Sprint `61C`'s `O(1)` dual `lift` peel (`lift(a) cmp lift(b) → a cmp b`, right-suffix bijection cancellation, and root-vs-lift check) into lock-free `RtDagView::peel_pair_rw` (packed into bit 31 of `out_g` to avoid local stack pointer parameters) and into `Cut64` (`cut64_apply_two_decide` & `cut64_loop_decide`). On `Omega(100k)`, `peel_pair_rw` resolves **100% (`16,666 / 16,666`) of `RangeTable_DAG` queries lock-free with `gc_ops = 0` and `rtH = 0`** (`1.0602×` SM cycles, `-1,061.6M` cycles vs `v10`).
   - Ported Sprint `61F`'s zero-`ropes`-load `rt_lookup_zero_chain` + inlined 1-load `RtHeadSlot` pre-filters (`rt_head_probe_zero`, `rt_head_probe_sym`), split shallow `rt_lookup_shallow` vs out-of-line deep `rt_lookup_deep_60f` (with unconstrained `rec.lo == 0 && rec.hi == DAG_SYM_INF` bypass + 1-cycle register `run_nxt` + `__shared__` `last_run_x` cache), tightened `eval_at`'s `RTF_EVAL`/`RTF_EVAL_ZERO` left-spine descent in registers (eliminating `RtEvalFrame` roundtrips and redundant `ld_rope_head`), placed `RangeTable_DAG` ahead of `Cut64` in `step_pair` when `track_rw()` is active (eliminating `44k+` wasted failed 64-node `Cut64` tree walks on `Tower1`), cached Phase-A rule-bucketing keys in `__shared__ s_rkeys[32]` (`O(n)` global loads instead of `O(n²)`), and hoisted `sub_hash_exact` + incremental `[lo, mid)` range stepping in `BitSlabView::transport_range_sync` / `cmp_canon_bits_sync` (`18×` faster exact 3-way `BitSlp` audit on `D(AltS1(8))`).
   - **Strict Uninterrupted Interleaved `AB+BA` (`A1_v10 → B1_v11 → B2_v11 → A2_v10`) vs Unmodified `v10`**:
     - **Group D (`34 / 34` terms) Sum**: `59.3825G → 57.9245G` SM cycles (**`1.0252×` sum / `1.0302×` GM, `32 / 34` SM-cycle wins**; **`1.0189×` wall sum / `1.0245×` wall GM**), led by `Omega(100k)` (**`1.0602×`**), `FC6_4step` (**`1.0530×`**), `Min_B68F0_Lin(8)` (**`1.0511×`**), `Comm4_Sq(3,10k)` (**`1.0484×`**), `Comm4_Sq(1/2)` (**`1.0409× / 1.0065×`**), `DoubleConj_m(4..8)` (**`1.0322×–1.0397×`**), `RC2^10/20/40` (**`1.0337×–1.0381×`**), and `SqAltF0F1(1..4)` (**`1.0046×–1.0317×`**).
     - **Group E `Tower1` (`I / K_I / C2C2`)**: **`1.1364× / 1.0822× / 1.0682×` ON TOP OF `v10`** (`-1,550.5M` SM cycles across the three towers alone — extending cumulative speedup over historical `v0.8` to **`~1.28×–1.31×`**!).
     - **Group E `extra_ab` (`15 / 15`) Sum**: `29.2563G → 27.6162G` SM cycles (**`1.0594×` sum / `1.0245×` GM**, **`1.0565×` wall sum**, saving **`1.640G` cycles**), plus **Group E4 `tests` (`538 / 538`)**: **`1.0128×` cyc / `1.0442×` wall**.
     - **Group F (`32 / 32` Cantor) Sum**: `4.2239G → 4.0853G` SM cycles (**`1.0339×` sum / `1.0204×` GM**, **`1.0298×` wall sum**; `10 / 10` wins on `SharedNestCant_UA_k1..10`, `6 / 6` on `Shared2VarCant_k1..6`, `4 / 4` on `T_DUAL_TQBF`).
     - **Group G (`19 / 19` Crucible-58) Sum**: `3.1573G → 3.0670G` SM cycles (**`1.0295×` sum / `1.0288×` GM, `17 / 19` wins**; **`1.0290×` wall sum**).
     - **Combined `D + E extra_ab` (49 terms)**: `88.6388G → 85.5407G` (**`1.0362×` cyc / `1.0309×` wall**, `-3.098G` cycles).
     - **Grand Combined `D + E + E4 + F + G` (100 terms + 538 `tests`)**: `100.4916G → 97.1080G` SM cycles (**`1.0348×` cyc / `1.0315×` wall**, saving **`3.384G` SM cycles**!).

2. **Group H (`--bench-singularity-61`) — Sprint `61B`/`61C`/`61D`/`61E` GPU Singularity Suite (`30 / 30 PASS` 100% On RTX 4080)** ([`main.cu`](../engines/in4in_cuda_v11/main.cu), [`in4in_cpu_ref.hpp`](../engines/in4in_cuda_v11/in4in_cpu_ref.hpp)):
   - All 30 terms execute **100% on RTX 4080** (`BetaQuery = 0`, `0` leaks, `0` CPU Golden Reference mismatches, `0` on-GPU oracle mismatches across `4,697` `RangeTable_DAG` + `9,303` `orig_fast_comm` + `6,744` `58C` checks in `B2`; standalone `--bench-singularity-61` exits `0` in **`35.88 s`**):
     - **H1 (`61B`) Live `OpNet` `ExpRocket(k)` (`k = 1..6`, `|ExpRocket(k)| = 15k + 167`)**: All 9 runs (`C2^2(ExpRocket(1..6))I` + `C2^6(ExpRocket(2,4,6))I`) confirm the **BF firewall (`pkB = 0`, `IO = 0`, `taint = 0`, `bQ = 0`, exact NF `I`)** with strictly linear GPU scaling (`8.47M` SM cyc/$k$, `R² = 0.995874`).
     - **H2 (`61C`) `DoubleConj(1..8)`**: All 8 pass (`exact NF = C8`, `pkB = 0`, `IO = 0`, `0` audit mismatches; `105.26M` SM cyc/$m$, `R² = 0.993908`).
     - **H3 (`61C`) `D(AltS1(1..8))`**: All 8 pass (`pkB = 0`, `IO = 0`, `0` audit mismatches), including `D(AltS1(8))` (`ast=1591`, `u=2124`) in **`459.45 ms`** sound + full 3-way `BitSlp` audit (`411/411` `gc`, `453/453` `orig`, `419/419` `58C`).
     - **H4 (`61D`) `utP0Contract` (`ast=13`) & `utSpineGtNB` (`ast=38`, `dComm=0`, `NF=I`)**: Both pass (`pkB = 0`, `IO = 0`, `bQ = 0`).
     - **H5 (`60E`/`61E`) `Cpl_H7jK1_ZeroC4e1/e2` (`38`c / `44` AST twins, `u=1500+`) & `Cpl_H7jK1_IterMyc_n4e1` (`50`c / `57` AST, `u=2500+` crossing Sprint `61E` onset 1,830)**: All 3 pass 100% on GPU (`BetaQuery = 0`, `0` host roundtrips, `Par = OK`, `0` leaks, `0` audit mismatches across `2,362` `orig` + `59` `gc` + `1,730` `58C` checks), confirming the sound `gc_taint = 1` self-application latch with smooth on-GPU `L1BitSlp` fallback (`pkB = 2..27, IO = 0..1`).

3. **Hard ABI, Compiler Hygiene, `58C` Conservation & Combined Oracle Gate (`100% PASS`)**:
   - `0` warnings (`/W4 /EHsc`), `+0 B` across all `11 + 1` GPU ABI POD structs (`sizeof(RtHeadSlot) == 8 B`) and all 13 engine slab POD structs, **`LOCAL: 0`** on all `7 / 7` kernels, **`532 / 532` `tests_eal`**, **`538 / 538` `tests`**, **`124,034–124,089` on-GPU `58C` `oa = ob ⇒ a_∞ = 0` checks (`0` violations)**, and **`54,168` combined exact on-GPU `BitSlp` + Origin oracle checks (`0` mismatches)**!

---

## 2. Compiler Hygiene, ABI POD Gate & `cuobjdump` / `ptxas` Verification (`[实测]`)

### 2.1 `11 + 1` GPU ABI POD Struct Sizes (`+0 B` Change, `static_assert` + Runtime Verified)

All sizes are enforced at compile time via `static_assert` in [`in4in_abi.cuh`](../engines/in4in_cuda_v11/in4in_abi.cuh) and [`in4in_rangetable_device.cuh`](../engines/in4in_cuda_v11/in4in_rangetable_device.cuh), and verified at runtime:

| Struct Category | Verified `sizeof(...)` (`static_assert` + Runtime Print) | Delta vs `v10` |
|---|---|---:|
| **11 Unchanged Core ABI Structs** | `L0Slot=32B`, `L0BkSlot=32B`, `IOMsg=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `CancelSlot=64B`, `OrbitSlot=64B` | **`+0 B`** |
| **Packed `RangeTable_DAG` Head (`+1`)** | `RtHeadSlot = 8B` (`epoch:12 \| head20:20 \| sym_mask32:32`) | **`+0 B`** |
| **13 Engine Slab POD Structs** | `RwNode=16B`, `RwAff=32B`, `DagRope=64B`, `DagJump=32B`, `RtRec=32B`, `EqMemo=64B`, `ZeroEval=16B`, `K1Memo=32B`, `WordOrd=16B`, `L0Rw=8B`, `L0BkRw=32B`, `JumpHdr=8B`, `JumpBlk=128B` | **`+0 B`** |

### 2.2 `cuobjdump --dump-resource-usage` & `ptxas -v` Kernel Resource Table (`sm_89`)

Final build exited `0` with **`0` compiler warnings** (`/W4 /EHsc`):

| CUDA Kernel Entry (`sm_89`) | `REG` | `STACK` (B) | `SHARED` (B) | **`LOCAL` (B)** | `ptxas` Spill (St / Ld B) | Delta vs `v10` |
|---|---:|---:|---:|---:|---:|---|
| `k_in4in_omega_coalesced_gpu` | 40 | 128 | 0 | **0** | 0 / 0 | Identical (`+0`) |
| `k_in4in_batched_eal_gpu` | 40 | 272 | 0 | **0** | 0 / 0 | Identical (`+0`) |
| `k_in4in_allocator_coalescing_bench` | 56 | 0 | 64 | **0** | 0 / 0 | Identical (`+0`) |
| `k_test_dag_jumprope_symmask_gpu` | 228 | 496 | 16,336 | **0** | 0 / 0 | `-16 B` stack, `0` spills |
| `k_test_jumprope_fibword_gpu` | 255 | 23,088 | 0 | **0** | **92 / 68** | **`-48 B` spill stores**, `-8 B` stack |
| `k_test_cut64_soundness_gpu` | 255 | 32,368 | 0 | **0** | 72 / 184 | Identical (`+0`) |
| `k_in4in_full_device_reduce` | 255 | 34,144 | 16,680 | **0** | **188 / 180** | **`+0 / +0 B` spills**, `+48 B` smem (`s_rkeys[32]`) |

> **Zero-Spill Hot Helper Proof (`ptxas -v`)**: Every `v11`-added or upgraded `RtDagView` & audit device helper compiles with **`0 B` stack frame, `0 B` spill stores, and `0 B` spill loads**: `RtDagView::peel_pair_rw`, `RtDagView::rt_lookup_zero_chain`, `RtDagView::rt_lookup_shallow`, `RtDagView::rt_lookup_deep_60f`, `RtDagView::eval_at`, `RtDagView::decide_pair_ord_peeled`, `L0NetView::audit_dup_ann_cold`, and `L0NetView::audit_dup_comm_cold`. (`decide_pair_ord_locked` has `0 B` stack, `4 B` spill stores / `0 B` spill loads — a single cold-path register save outside the 32-lane fast path.)

---

## 3. Strict Interleaved `AB+BA` Protocol & Thermal / DVFS Telemetry (`[实测]`)

Executed uninterrupted back-to-back in symmetric **`A1 (v10) → B1 (v11) → B2 (v11) → A2 (v10)`** order against the unmodified [`in4in_cuda_v10`](../engines/in4in_cuda_v10/) binary with identical explicit corpus paths (`tests_eal`, `tests`), followed immediately by standalone `--bench-cantor`, `--bench-crucible-58`, and `--bench-singularity-61` CLI verification:

| Leg | Binary / Command | Wall Dur (s) | GPU Pre (`°C / P / SM / MEM / W`) | GPU Post (`°C / P / SM / MEM / W`) | Verdict | `BetaQuery` | `58C` Audited (`Viol`) |
|---|---|---:|---|---|---|---|---:|
| `A1_v10` | Unmodified `v10` | 349.53 s | `56°C / P8 / 210 / 405 MHz / 3.78 W` | `70°C / P4 / 2445 / 6001 MHz / 40.60 W` | ALL PASS (A–G) | **0** | `117,320` (**0**) |
| `B1_v11` | Final `v11` | 375.22 s | `70°C / P4 / 2445 / 6001 MHz / 40.60 W` | `69°C / P0 / 2445 / 9001 MHz / 42.80 W` | ALL PASS (A–H) | **0** | `124,034` (**0**) |
| `B2_v11` | Final `v11` | 385.85 s | `69°C / P4 / 2445 / 6001 MHz / 42.15 W` | `71°C / P0 / 2445 / 9001 MHz / 43.58 W` | ALL PASS (A–H) | **0** | `124,089` (**0**) |
| `A2_v10` | Unmodified `v10` | 353.96 s | `70°C / P4 / 2445 / 6001 MHz / 42.05 W` | `69°C / P4 / 2445 / 6001 MHz / 40.65 W` | ALL PASS (A–G) | **0** | `117,329` (**0**) |
| `CLI_F` | `v11 --bench-cantor` | 12.70 s | `69°C / P4 / 2445 / 6001 MHz / 37.90 W` | `70°C / P0 / 2445 / 9001 MHz / 43.72 W` | `32/32` PASS (`rc=0`) | **0** | `4,885` (**0**) |
| `CLI_G` | `v11 --bench-crucible-58` | 12.39 s | `70°C / P0 / 2445 / 9001 MHz / 43.72 W` | `70°C / P4 / 2445 / 6001 MHz / 42.00 W` | `19/19` PASS (`rc=0`) | **0** | `2,138` (**0**) |
| `CLI_H` | `v11 --bench-singularity-61` | 35.88 s | `70°C / P4 / 2445 / 6001 MHz / 42.00 W` | `72°C / P0 / 2445 / 9001 MHz / 43.68 W` | `30/30` PASS (`rc=0`) | **0** | `6,716` (**0**) |

> **Thermal & DVFS Disclosure**:
> 1. `B1_v11` (`375.22 s`) and `B2_v11` (`385.85 s`) take ~25–32 s longer total wall time than `A1/A2` (`349.53 / 353.96 s`) strictly because `v11` runs the new 30-term Group H (`--bench-singularity-61`) suite + 30 full on-GPU 3-way audits (~36 s standalone) on top of Groups A–G.
> 2. `A1_v10` started cool (`56°C / P8`), whereas `B1_v11`, `B2_v11`, and `A2_v10` ran in steady-state thermal equilibrium (`69–71°C`, SM clock locked at `2445 MHz`, ~40.6–43.6 W). Transient laptop P-state shifts between `P0` (9001 MHz mem) and `P4` (6001 MHz mem) during CPU-side golden reference gaps cause minor wall-clock jitter on sub-100 ms terms (e.g., `RC2^10/20/40`, `Comm4_Sq(1)`, `Comm4_Sq(3,10k)`), which is why **both wall-clock ms AND clock-invariant on-device SM cycles (`clock64()`)** are reported for every single benchmark.

---

## 4. Interleaved `AB+BA` Results: Groups A, B, C, E (`Tower1` & Corpus) (`[实测]`)

### 4.1 Groups A, B, C & E4 (`tests` Non-EAL Corpus)

| Suite / Workload | `v10` Mean (`A1/A2`) | `v11` Mean (`B1/B2`) | Ratio (`v11` vs `v10`) | Parity / Audits |
|---|---:|---:|---:|---|
| Group A: `Omega` 65,536 Striped | 42.09 ms (1.558 GIPS) | 42.25 ms (1.551 GIPS) | 0.9962× (unchanged kernel) | `65.536M` commits, `100%` coal |
| Group B: `tests_eal` 1,024 Bucketed | 3.68 ms | **3.61 ms** | **1.0210×** (unchanged kernel) | **`532 / 532` PASS** |
| Group B: `tests_eal` 65,536 Bucketed | 6.03 ms (0.536 GIPS) | **5.94 ms (0.544 GIPS)** | **1.0150×** (unchanged kernel) | `100%` uniform, `100%` coal |
| Group C: Warp-Arena Allocator | `111.534×` vs Global (`0` leaks) | **`112.475×`** vs Global (`0` leaks) | **1.0084×** (unchanged kernel) | `40,960` pop/push, `0` live |
| **Group E4: `tests` Non-EAL Corpus** | 2,190.43 ms (`4,471.56M` cyc) | **2,097.76 ms (`4,414.98M` cyc)** | **`1.0442×` wall / `1.0128×` cyc** | **`538 / 538` PASS**, `bQ=0` |

### 4.2 Group E `extra_ab` (`15 / 15` incl. `Tower1`): Massive `+6.8%–+13.6%` `Tower1` Surge On Top of `v10` (`[实测]` `AB+BA`)

| # | Benchmark | `v10` Mean ms (`M cyc`) | `v11` Mean ms (`M cyc`) | **Wall (`v11/v10`)** | **Cyc (`v11/v10`)** | `v11` vs `v0.4` (cyc) | Ref `v0.8` (`M cyc` `[58F]`) | `v11` `pkB` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | **`Tower1(I)`** | 169.44 (`414.17M`) | **149.58 (`364.47M`)** | **1.1328×** | **1.1364×** | `0.9341×` | `465.6M` (`~1.277×`) | **0** |
| 2 | **`Tower1(K_I)`** | 2,455.69 (`6,005.29M`) | **2,275.94 (`5,549.14M`)** | **1.0790×** | **1.0822×** | `0.9370×` | `7,255.9M` (`~1.308×`) | **0** |
| 3 | **`Tower1(C2C2)`** | 6,687.48 (`16,355.13M`) | **6,279.19 (`15,310.47M`)** | **1.0650×** | **1.0682×** | `0.9530×` | `19,815.4M` (`~1.294×`) | **0** |
| 4 | `SqAlt1_LApp` | 201.10 (`490.13M`) | **195.51 (`476.54M`)** | **1.0286×** | **1.0285×** | **1.0544×** | `520.9M` | 0 |
| 5 | `MinB68_4_LApp` | 500.79 (`1,220.82M`) | **489.28 (`1,192.95M`)** | **1.0235×** | **1.0234×** | `0.9491×` | `1,291.2M` | 0 |
| 6 | `DRD_abelian` | 3.33 (`7.91M`) | 3.39 (`8.07M`) | 0.9832× | 0.9804× | `0.9968×` | `8.4M` | 0 |
| 7 | `M0_dir_cex` | 7.05 (`16.97M`) | 7.35 (`17.64M`) | 0.9584× | 0.9620× | `0.9408×` | `17.6M` | 0 |
| 8 | `C2_C2_C2` | 3.90 (`9.35M`) | 3.95 (`9.42M`) | 0.9872× | 0.9926× | `0.9685×` | `9.8M` | 0 |
| 9 | `SelfApp_Dup` | 1.42 (`3.27M`) | 1.46 (`3.30M`) | 0.9703× | 0.9888× | `0.9551×` | `3.4M` | 0 |
| 10 | `AltS1(14)` | 1,286.01 (`3,135.33M`) | **1,281.58 (`3,124.94M`)** | **1.0035×** | **1.0033×** | **2.2852×** | `3,240.4M` | 0 |
| 11 | `MinB68(32)` | 116.50 (`283.85M`) | **113.49 (`276.52M`)** | **1.0265×** | **1.0265×** | **1.4182×** | `298.6M` | 0 |
| 12 | `T_swap(4)` | 9.97 (`23.27M`) | **9.57 (`22.97M`)** | **1.0422×** | **1.0133×** | `0.9777×` | `23.7M` | 0 |
| 13 | `nest_L_k3_d4` | 187.33 (`422.81M`) | **185.29 (`408.57M`)** | **1.0110×** | **1.0349×** | `0.8992×` | `426.3M` | 44 |
| 14 | `D(AltS1(4))` | 115.22 (`280.73M`) | **112.79 (`274.84M`)** | **1.0215×** | **1.0214×** | **1.9997×** | `287.0M` | 0 |
| 15 | `D(AltS1(6))` | 240.95 (`587.29M`) | **236.45 (`576.36M`)** | **1.0190×** | **1.0190×** | **2.1171×** | `593.1M` | 0 |
| — | **Group E `extra_ab` Sum (15)** | **11,986.18 ms (`29.256G`)** | **11,344.82 ms (`27.616G`)** | **1.0565×** | **1.0594×** (`11/15`, GM `1.0245×`) | — | `34.257G` (`~1.240×`) | — |

---

## 5. Interleaved `AB+BA` Results: All `34 / 34` Group D Benchmarks (`[实测]`)

Every single Group D term ran with **`BetaQuery = 0`, `IO = 0`, `pkB = 0`, `pkBP = 0`, `pkZ = 0`, `Par = OK`, `0Lk = OK`**:

| # | Benchmark | `v10` Mean ms (`M cyc`) | `v11` Mean ms (`M cyc`) | Wall (`v11/v10`) | **Cyc (`v11/v10`)** | `A1/A2` (`M cyc`) | `B1/B2` (`M cyc`) | `h` / `lj` / `peel` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `DoubleConj_m(4)` | 268.70 (`445.45M`) | **260.99 (`428.45M`)** | **1.0295×** | **1.0397×** | `444.0 / 446.9` | `426.8 / 430.1` | `7 / 0 / 0` |
| 2 | `DoubleConj_m(5)` | 225.53 (`551.28M`) | **217.73 (`530.67M`)** | **1.0358×** | **1.0388×** | `552.7 / 549.9` | `531.3 / 530.0` | `7 / 0 / 0` |
| 3 | `DoubleConj_m(6)` | 272.71 (`666.64M`) | **263.76 (`642.98M`)** | **1.0340×** | **1.0368×** | `666.8 / 666.4` | `643.0 / 643.0` | `7 / 0 / 0` |
| 4 | `DoubleConj_m(7)` | 324.84 (`794.10M`) | **314.30 (`766.26M`)** | **1.0335×** | **1.0363×** | `793.1 / 795.1` | `765.5 / 767.0` | `7 / 0 / 0` |
| 5 | `DoubleConj_m(8)` | 377.90 (`923.86M`) | **367.18 (`895.08M`)** | **1.0292×** | **1.0322×** | `924.9 / 922.8` | `893.7 / 896.5` | `8 / 0 / 0` |
| 6 | `Min_B68F0_Lin(8)` | 33.41 (`81.47M`) | **31.87 (`77.51M`)** | **1.0484×** | **1.0511×** | `81.4 / 81.5` | `77.8 / 77.2` | `5 / 0 / 0` |
| 7 | `Min_B68F0_Lin(16)` | 61.39 (`149.94M`) | **59.15 (`144.01M`)** | **1.0378×** | **1.0412×** | `149.1 / 150.8` | `143.7 / 144.3` | `6 / 0 / 0` |
| 8 | `Min_B68F0_Lin(24)` | 88.83 (`216.97M`) | **86.72 (`211.25M`)** | **1.0244×** | **1.0271×** | `217.5 / 216.4` | `211.7 / 210.8` | `6 / 0 / 0` |
| 9 | `AltB68B0101_S1(4)` | 87.78 (`214.38M`) | **85.01 (`207.12M`)** | **1.0326×** | **1.0351×** | `215.2 / 213.6` | `207.4 / 206.8` | `13 / 163 / 0` |
| 10 | `AltB68B0101_S1(6)` | 165.37 (`404.20M`) | **160.78 (`391.89M`)** | **1.0286×** | **1.0314×** | `408.4 / 400.0` | `390.9 / 392.8` | `19 / 1,491 / 0` |
| 11 | `AltB68B0101_S1(8)` | 288.58 (`705.46M`) | **282.02 (`687.54M`)** | **1.0233×** | **1.0261×** | `705.0 / 705.9` | `685.4 / 689.7` | `26 / 5,485 / 0` |
| 12 | `AltB68B0101_S1(10)` | 485.58 (`1,187.11M`) | **478.22 (`1,165.98M`)** | **1.0154×** | **1.0181×** | `1191.7 / 1182.5` | `1167.7 / 1164.2` | `33 / 14,909 / 0` |
| 13 | **`AltB68B0101_S1(12)`** | 807.16 (`1,973.53M`) | **805.73 (`1,964.68M`)** | **1.0018×** | **1.0045×** | `1970.1 / 1976.9` | `1967.7 / 1961.6` | `40 / 34,002 / 0` |
| 14 | `C2_C2->C4` | 1.13 (`2.50M`) | 1.14 (`2.60M`) | 0.9870× | 0.9629× | `2.5 / 2.5` | `2.6 / 2.6` | `3 / 0 / 0` |
| 15 | `dist_1` | 43.40 (`105.89M`) | **41.89 (`101.94M`)** | **1.0358×** | **1.0388×** | `106.3 / 105.5` | `101.8 / 102.1` | `5 / 0 / 0` |
| 16 | `dist_2` | 50.60 (`123.52M`) | **49.96 (`121.60M`)** | **1.0128×** | **1.0157×** | `124.0 / 123.0` | `122.1 / 121.1` | `5 / 0 / 0` |
| 17 | `dist_3` | 58.60 (`143.10M`) | **56.73 (`138.10M`)** | **1.0328×** | **1.0362×** | `143.3 / 142.9` | `138.3 / 137.9` | `5 / 0 / 0` |
| 18 | `dist_4` | 64.92 (`158.15M`) | **63.11 (`152.53M`)** | **1.0287×** | **1.0369×** | `158.4 / 157.9` | `153.4 / 151.7` | `5 / 0 / 0` |
| 19 | `dist_5` | 79.69 (`173.78M`) | **70.84 (`167.31M`)** | **1.1250×** | **1.0387×** | `175.1 / 172.5` | `167.8 / 166.8` | `5 / 0 / 0` |
| 20 | `dist_6` | 79.70 (`188.68M`) | **77.14 (`182.55M`)** | **1.0332×** | **1.0336×** | `188.1 / 189.2` | `182.1 / 183.0` | `5 / 0 / 0` |
| 21 | `RC2^10` | 19.60 (`46.60M`) | 19.91 (**`44.89M`**) | 0.9841× | **1.0381×** | `47.0 / 46.2` | `44.5 / 45.3` | `5 / 0 / 0` |
| 22 | `RC2^20` | 35.59 (`82.84M`) | 35.97 (**`80.07M`**) | 0.9894× | **1.0346×** | `82.5 / 83.1` | `79.4 / 80.8` | `5 / 0 / 0` |
| 23 | `RC2^40` | 71.49 (`163.41M`) | 73.12 (**`158.08M`**) | 0.9777× | **1.0337×** | `162.6 / 164.2` | `159.3 / 156.8` | `5 / 0 / 0` |
| 24 | `SqAltF0F1(1)` | 21.19 (`46.39M`) | **19.96 (`44.96M`)** | **1.0618×** | **1.0317×** | `45.6 / 47.1` | `45.0 / 44.9` | `7 / 0 / 0` |
| 25 | `SqAltF0F1(2)` | 72.42 (`153.98M`) | **66.04 (`149.36M`)** | **1.0966×** | **1.0309×** | `152.8 / 155.1` | `148.3 / 150.4` | `12 / 24 / 0` |
| 26 | `SqAltF0F1(3)` | 269.31 (`635.70M`) | **262.93 (`618.19M`)** | **1.0242×** | **1.0283×** | `632.6 / 638.8` | `615.1 / 621.3` | `21 / 2,535 / 0` |
| 27 | **`SqAltF0F1(4)`** | 1,335.25 (`3,264.94M`) | **1,332.79 (`3,250.06M`)** | **1.0018×** | **1.0046×** | `3260.6 / 3269.3` | `3238.1 / 3262.0` | `37 / 26,837 / 0` |
| 28 | **`SqAltF0F1(5)`** | 8,101.53 (`19,811.25M`) | 8,138.89 (`19,848.41M`) | 0.9954× | 0.9981× | `19876.8 / 19745.7` | `19879.1 / 19817.8` | `69 / 201,257 / 0` |
| 29 | `Comm4_Sq(1)` | 277.65 (`185.34M`) | 284.06 (**`178.06M`**) | 0.9775× | **1.0409×** | `183.8 / 186.9` | `181.5 / 174.6` | `13 / 139 / 0` |
| 30 | **`Comm4_Sq(2)`** | 1,855.15 (`4,485.61M`) | **1,840.85 (`4,456.85M`)** | **1.0078×** | **1.0065×** | `4484.9 / 4486.4` | `4457.2 / 4456.6` | `42 / 37,837 / 0` |
| 31 | `Comm4_Sq(3,10k)` | 903.31 (`2,208.42M`) | 942.73 (**`2,106.45M`**) | 0.9582× | **1.0484×** | `2193.7 / 2223.2` | `2109.4 / 2103.5` | `5 / 0 / 0` |
| 32 | `FC6_4step` | 64.09 (`156.50M`) | **61.05 (`148.63M`)** | **1.0497×** | **1.0530×** | `156.6 / 156.5` | `147.7 / 149.6` | `24 / 227 / 0` |
| 33 | `FC10_4step` | 94.50 (`230.92M`) | **90.92 (`221.46M`)** | **1.0394×** | **1.0427×** | `231.3 / 230.5` | `221.1 / 221.9` | `36 / 459 / 0` |
| 34 | **`Omega(100k)`** | 7,647.33 (`18,700.58M`) | **7,234.72 (`17,639.01M`)** | **1.0570×** | **1.0602×** | `18741.4 / 18659.7` | `17660.0 / 17618.0` | **`0 / 0 / 16,666`** |
| — | **Group D Summary (34)** | **24,634.21 ms (`59.383G`)** | **24,178.21 ms (`57.925G`)** | **1.0189× sum / 1.0245× GM (`27/34`)** | **1.0252× sum / 1.0302× GM (`32/34`)** | — | — | — |
| — | **Combined D + E `extra_ab` (49)** | **36,620.39 ms (`88.639G`)** | **35,523.03 ms (`85.541G`)** | **1.0309× sum** | **1.0362× sum** | — | — | — |
| — | **Grand D + E + E4 + F + G (100+538)** | **41,847.39 ms (`100.492G`)** | **40,570.50 ms (`97.108G`)** | **1.0315× sum** | **1.0348× sum** | — | — | — |

---

## 6. Interleaved `AB+BA` Results: Group F (`32 / 32` Cantor) & Group G (`19 / 19` Crucible-58) (`[实测]`)

### 6.1 Group F (`--bench-cantor`, `32 / 32` PASS)

All 32 terms ran 100% on RTX 4080 (`BetaQuery = 0`, `IO = 0`, `pkB = 0`, `pkZ = 0`, `pkBP = 0`, `0` host fallbacks, `0` leaks, 100% CPU Golden Reference parity, standalone `--bench-cantor` exited `0` in `12.70 s`) with full on-GPU 3-way exact `BitSlp` + `58C` conservation audit (`2,907` `RangeTable_DAG` + `5,689` `orig_fast_comm` + `4,885` `58C` = **`0` mismatches / `0` violations**):

- **Group F Sum (`32 / 32`, `AB+BA` Mean)**: `v10 = 4.2239G` cyc (`1,740.18 ms`) → **`v11 = 4.0853G` cyc (`1,689.81 ms`)** = **`1.0339×` SM-cycle speedup (`1.0204×` GM, `23 / 32` wins)** / **`1.0298×` wall speedup (`24 / 32` wins)**!
- **Family Highlights & Exact Linear Scaling (`[实测]`)**:
  - `SharedNestCant_UA_k1..10`: **`10 / 10` wins (`1.0140×–1.0514×` cyc)**, `peel = 6..42`; **`20.13M` SM cyc/$k$ (`R² = 0.999585`)**, **`8.26 ms/k` (`R² = 0.999588`)** (`k=10` in `89.89 ms` / `218.98M` cyc, `1.0425×` vs `v10`).
  - `Shared2VarCant_k1..6`: **`6 / 6` wins (`1.0437×–1.0601×` cyc)**, `peel = 12..52`; **`40.91M` SM cyc/$k$ (`R² = 0.999865`)**, **`16.77 ms/k` (`R² = 0.999889`)** (`k=6` in `111.18 ms` / `270.96M` cyc, `1.0499×` vs `v10`).
  - `SharedNestSq_UA_k1..10`: **`9.47M` SM cyc/$k$ (`R² = 0.999322`)**, `peel = 4..22` (`k5 = 1.0035×`, `k10 = 1.0003×`; `k1..4,6..9 = 0.9689×–0.9947×` — see §9 trade-off disclosure).
  - `T_DUAL_TQBF(E/A/AE/EA_x0)`: **`4 / 4` wins (`1.0261×–1.0383×` cyc)** (`99.39 / 90.70 / 146.45 / 147.12 ms`).

### 6.2 Group G (`--bench-crucible-58`, `19 / 19` PASS, `17 / 19` Wins vs `v10`)

All 19 Sprint `58B`/`58D` adversarial terms execute **100% on RTX 4080** (standalone `--bench-crucible-58` verified `rc = 0` in `12.39 s`, `BetaQuery = 0`, `0` leaks, `0` CPU mismatches, `0` audit mismatches across `1,658` `gc` + `2,626` `orig` + `2,138` `58C` checks):

| # | Term | `v10` Mean ms (`M cyc`) | `v11` Mean ms (`M cyc`) | Wall (`v11/v10`) | **Cyc (`v11/v10`)** | `v11` `peel` | `58C` (`viol/aud`) |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `SqC2_Cant(1,1)` | 15.74 (`38.18M`) | 15.82 (`38.39M`) | 0.9947× | 0.9944× | 6 | `0 / 46` |
| 2 | `SqC2_Cant(3,1)` (`taint=1`) | 34.37 (`83.59M`) | **34.20 (`82.00M`)** | **1.0049×** | **1.0194×** | 14 | `0 / 114` |
| 3 | `SqC2_Cant(3,3)` | 39.37 (`95.75M`) | **37.22 (`90.55M`)** | **1.0577×** | **1.0574×** | 14 | `0 / 128` |
| 4 | **`SqC2_Cant(6,6)`** (`2.93e10` ops) | 86.42 (`210.53M`) | **83.26 (`202.84M`)** | **1.0380×** | **1.0379×** | **26** | `0 / 298` |
| 5 | `CantThenSqBox(2,2)` | 32.41 (`78.84M`) | **31.56 (`76.77M`)** | **1.0269×** | **1.0270×** | 14 | `0 / 106` |
| 6 | `CantThenSqBox(3,3)` | 45.25 (`110.16M`) | **43.88 (`106.79M`)** | **1.0312×** | **1.0316×** | 20 | `0 / 154` |
| 7 | **`HO_CantSq(3,1)`** (`7.84e45` ops) | 417.12 (`1,017.09M`) | **406.79 (`991.75M`)** | **1.0254×** | **1.0256×** | 0 | `0 / 600` |
| 8 | `VerI_Sq(2,3,2)` | 22.49 (`54.64M`) | **22.29 (`54.15M`)** | **1.0091×** | **1.0091×** | 0 | `0 / 17` |
| 9 | `utEqExp_H2(3)` | 2.14 (`5.03M`) | **2.09 (`4.95M`)** | **1.0247×** | **1.0173×** | 0 | `0 / 0` |
| 10 | `utEqExp_H2(4)` | 2.57 (`6.02M`) | **2.47 (`5.83M`)** | **1.0379×** | **1.0324×** | 0 | `0 / 0` |
| 11 | `utEqExp_H2(5)` | 2.82 (`6.68M`) | **2.72 (`6.47M`)** | **1.0390×** | **1.0317×** | 0 | `0 / 0` |
| 12 | `utEqExp_H2_comm3` | 5.76 (`13.92M`) | 5.93 (`14.18M`) | 0.9717× | 0.9812× | 2 | `0 / 10` |
| 13 | `T_EQ_TQBF(E_x0)` | 103.63 (`252.47M`) | **100.42 (`244.53M`)** | **1.0320×** | **1.0324×** | 0 | `0 / 84` |
| 14 | `T_EQ_TQBF(A_x0)` | 95.57 (`232.78M`) | **92.39 (`225.01M`)** | **1.0344×** | **1.0345×** | 0 | `0 / 78` |
| 15 | `T_EQ_TQBF(AE_x0)` | 153.90 (`374.98M`) | **150.73 (`367.29M`)** | **1.0210×** | **1.0210×** | 0 | `0 / 129` |
| 16 | `T_EQ_TQBF(EA_x0)` | 155.52 (`378.97M`) | **149.28 (`363.77M`)** | **1.0418×** | **1.0418×** | 0 | `0 / 128` |
| 17 | `utM1(u=500)` | 79.76 (`194.31M`) | **77.39 (`188.56M`)** | **1.0306×** | **1.0305×** | 1 | `0 / 243` |
| 18 | `ReadPN(true)` | 0.90 (`2.01M`) | **0.80 (`1.78M`)** | **1.1203×** | **1.1295×** | 0 | `0 / 2` |
| 19 | `ReadPN(false)` | 0.66 (`1.41M`) | **0.66 (`1.41M`)** | **1.0024×** | **1.0005×** | 0 | `0 / 1` |
| — | **Group G Summary (`19 / 19`)** | **1,296.39 ms (`3.157G`)** | **1,259.91 ms (`3.067G`)** | **1.0290× (`17/19`)** | **1.0295× (`17/19`, GM `1.0288×`)** | **97** | **`0 / 2,138`** |

---

## 7. Group H (`--bench-singularity-61`): Sprint `61B`/`61C`/`61D`/`61E` GPU Singularity Suite (`30 / 30 PASS` 100% On RTX 4080, `[实测]`)

All 30 terms execute **100% on RTX 4080 GPU** (`B1/B2` mean; standalone `--bench-singularity-61` verified `30 / 30 PASS`, `rc = 0` in `35.88 s`), with **`BetaQuery = 0`**, **`0` leaks**, **`0` CPU Golden Reference mismatches**, and **`0` on-GPU oracle mismatches / `58C` violations** across `4,697` `RangeTable_DAG` + `9,303` `orig_fast_comm` + `6,744` `58C` audits (`B2`; `4,697 / 9,287 / 6,720` in `B1`):

| # | Term | Family | `ast` | `u` | GPU ms (Mean) | SM Cycles (Mean) | Audit ms | `dAnn / dComm / oFC` | `gc / rtH` | `IO / pkB / taint` | `58C` (`viol/aud`) | Verdict |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `C2^2(ExpRocket(1))I` | `61B_ExpRocket` | 207 | 138 | 12.49 | `30.26M` | 17.04 | `15 / 2 / 2` | `13 / 21` | **`0 / 0 / 0`** | `0 / 15` | **PASS** |
| 2 | `C2^2(ExpRocket(2))I` | `61B_ExpRocket` | 222 | 168 | 16.49 | `39.97M` | 23.95 | `23 / 3 / 3` | `20 / 47` | **`0 / 0 / 0`** | `0 / 23` | **PASS** |
| 3 | `C2^2(ExpRocket(3))I` | `61B_ExpRocket` | 237 | 198 | 20.43 | `49.62M` | 31.15 | `31 / 4 / 4` | `27 / 77` | **`0 / 0 / 0`** | `0 / 31` | **PASS** |
| 4 | `C2^2(ExpRocket(4))I` | `61B_ExpRocket` | 252 | 228 | 23.87 | `57.99M` | 38.11 | `39 / 5 / 5` | `34 / 107` | **`0 / 0 / 0`** | `0 / 39` | **PASS** |
| 5 | `C2^2(ExpRocket(5))I` | `61B_ExpRocket` | 267 | 258 | 29.11 | `65.02M` | 51.09 | `47 / 6 / 6` | `41 / 137` | **`0 / 0 / 0`** | `0 / 47` | **PASS** |
| 6 | `C2^2(ExpRocket(6))I` | `61B_ExpRocket` | 282 | 288 | 34.27 | `72.85M` | 56.43 | `55 / 7 / 7` | `48 / 167` | **`0 / 0 / 0`** | `0 / 55` | **PASS** |
| 7 | `C2^6(ExpRocket(2))I` | `61B_ExpRocket_Sq6` | 242 | 224 | 25.85 | `59.65M` | 38.15 | `39 / 7 / 7` | `32 / 62` | **`0 / 0 / 0`** | `0 / 39` | **PASS** |
| 8 | `C2^6(ExpRocket(4))I` | `61B_ExpRocket_Sq6` | 272 | 284 | 33.17 | `76.66M` | 52.11 | `55 / 9 / 9` | `46 / 122` | **`0 / 0 / 0`** | `0 / 55` | **PASS** |
| 9 | `C2^6(ExpRocket(6))I` | `61B_ExpRocket_Sq6` | 302 | 344 | 39.41 | `92.37M` | 69.47 | `71 / 11 / 11` | `60 / 182` | **`0 / 0 / 0`** | `0 / 71` | **PASS** |
| 10 | `DoubleConj(1)` (`NF=C8`) | `61C_DoubleConj` | 879 | 589 | 64.80 | `155.03M` | 100.16 | `74 / 29 / 29` | `68 / 375` | `0 / 0 / 0` | `0 / 74` | **PASS** |
| 11 | `DoubleConj(2)` (`NF=C8`) | `61C_DoubleConj` | 883 | 815 | 99.21 | `241.71M` | 185.10 | `158 / 83 / 83` | `144 / 682` | `0 / 0 / 0` | `0 / 158` | **PASS** |
| 12 | `DoubleConj(3)` (`NF=C8`) | `61C_DoubleConj` | 887 | 1,041 | 135.23 | `329.57M` | 290.12 | `242 / 137 / 137` | `220 / 998` | `0 / 0 / 0` | `0 / 242` | **PASS** |
| 13 | `DoubleConj(4)` (`NF=C8`) | `61C_DoubleConj` | 891 | 1,267 | 173.59 | `423.05M` | 424.82 | `326 / 191 / 191` | `296 / 1,314` | `0 / 0 / 0` | `0 / 326` | **PASS** |
| 14 | `DoubleConj(5)` (`NF=C8`) | `61C_DoubleConj` | 895 | 1,493 | 216.70 | `528.25M` | 580.31 | `410 / 245 / 245` | `372 / 1,628` | `0 / 0 / 0` | `0 / 410` | **PASS** |
| 15 | `DoubleConj(6)` (`NF=C8`) | `61C_DoubleConj` | 899 | 1,719 | 263.24 | `641.71M` | 787.25 | `494 / 299 / 299` | `448 / 1,942` | `0 / 0 / 0` | `0 / 494` | **PASS** |
| 16 | `DoubleConj(7)` (`NF=C8`) | `61C_DoubleConj` | 903 | 1,945 | 313.98 | `765.43M` | 1,015.17 | `578 / 353 / 353` | `524 / 2,256` | `0 / 0 / 0` | `0 / 578` | **PASS** |
| 17 | `DoubleConj(8)` (`NF=C8`) | `61C_DoubleConj` | 907 | 2,171 | 367.21 | `895.23M` | 1,279.50 | `662 / 407 / 407` | `600 / 2,570` | `0 / 0 / 0` | `0 / 662` | **PASS** |
| 18 | `D(AltS1(1))` | `61C_D_AltS1` | 117 | 192 | 17.56 | `42.63M` | 25.95 | `35 / 16 / 6` | `35 / 73` | `0 / 0 / 0` | `0 / 45` | **PASS** |
| 19 | `D(AltS1(2))` | `61C_D_AltS1` | 436 | 399 | 42.19 | `102.68M` | 75.65 | `59 / 28 / 16` | `65 / 351` | `0 / 0 / 0` | `0 / 71` | **PASS** |
| 20 | `D(AltS1(3))` | `61C_D_AltS1` | 502 | 597 | 70.39 | `171.43M` | 158.18 | `102 / 45 / 27` | `117 / 866` | `0 / 0 / 0` | `0 / 120` | **PASS** |
| 21 | `D(AltS1(4))` | `61C_D_AltS1` | 821 | 910 | 112.67 | `274.52M` | 298.60 | `147 / 62 / 38` | `167 / 1,588` | `0 / 0 / 0` | `0 / 171` | **PASS** |
| 22 | `D(AltS1(5))` | `61C_D_AltS1` | 887 | 1,140 | 163.38 | `398.17M` | 526.87 | `198 / 79 / 49` | `223 / 2,473` | `0 / 0 / 0` | `0 / 228` | **PASS** |
| 23 | `D(AltS1(6))` | `61C_D_AltS1` | 1,206 | 1,485 | 238.41 | `581.17M` | 879.15 | `251 / 96 / 60` | `281 / 3,446` | `0 / 0 / 0` | `0 / 287` | **PASS** |
| 24 | `D(AltS1(7))` | `61C_D_AltS1` | 1,272 | 1,747 | 326.94 | `797.14M` | 2,226.21 | `310 / 113 / 71` | `345 / 4,602` | `0 / 0 / 0` | `0 / 352` | **PASS** |
| 25 | **`D(AltS1(8))`** | `61C_D_AltS1` | 1,591 | 2,124 | **459.45** | `1,120.21M` | 14,508.71 | `371 / 130 / 82` | `411 / 6,000` | **`0 / 0 / 0`** | `0 / 419` | **PASS** |
| 26 | `utP0Contract` | `61D_ContextTyping` | **13** | 12 | 1.54 | `3.55M` | 1.80 | `2 / 0 / 0` | `1 / 0` | `0 / 0 / 0` | `0 / 2` | **PASS** |
| 27 | `utSpineGtNB` (`NF=I, 0 COMM`) | `61D_SpineGtNB` | **38** | 19 | 1.57 | `2.89M` | 1.30 | `0 / 0 / 0` | `0 / 0` | `0 / 0 / 1` | `0 / 0` | **PASS** |
| 28 | **`Cpl_H7jK1_ZeroC4e1`** (`38`c) | `60E_ZeroC38` | **44** | 1,521 | **84.55** | `205.93M` | 125.75 | `287 / 545 / 348` | `15 / 0` | `1 / 25 / 1`† | `0 / 499` | **PASS** |
| 29 | **`Cpl_H7jK1_ZeroC4e2`** (`38`c) | `60E_ZeroC38` | **44** | 1,509 | **86.56** | `210.88M` | 121.73 | `336 / 466 / 311` | `30 / 0` | `0 / 2 / 1`† | `0 / 475` | **PASS** |
| 30 | **`Cpl_H7jK1_IterMyc_n4e1`** (`50`c) | `61E_IterMyc50` | **57** | 2,520 | **149.47** | `364.31M` | 219.09 | `499 / 916 / 633` | `14 / 0` | `0 / 27 / 1`† | `0 / 756` | **PASS** |
| — | **Group H Summary (`30 / 30`)** | **61B+61C+61D+60E+61E** | — | — | **3,623.73 ms** | **`8.800G`** | — | — | — | **`27/30` zero-BitSlp** | **`0 / 6,744`** | **ALL PASS** |

> † **Sound `rw_tainted` Latch on Non-Linear Self-Applicative `H7jK1` Combinators (H5)**: Just as `SqC2_Cant(3,1)` in Group G (`58B`) triggers `gc_taint = 1`, the three non-terminating self-applicative `H7jK1` witnesses (`Cpl_H7jK1_ZeroC4e1/e2` at `u = 1500+` and `Cpl_H7jK1_IterMyc_n4e1` at `u = 2500+`, crossing Sprint `61E`'s onset at `u = 1,830`) legitimately trigger `check_rw_id_sync` (`gc_taint = 1`), smoothly falling back to on-GPU `L1BitSlp` (`pkB = 2..27`, `IO = 0..1`, zero host roundtrips, **`BetaQuery = 0`**, `Par = OK`, `0` leaks, and `0` audit mismatches across `2,362` `orig` + `59` `gc` + `1,730` `58C` checks). Meanwhile, **all `9 / 9` `61B` `ExpRocket(k)` live `OpNet` runs** verify the exact **BF firewall (`pkB = 0`, `IO = 0`, `taint = 0`, `bQ = 0`, exact NF `I`)** with `|ExpRocket(k)| == 15k + 167` asserted at runtime!

---

## 8. On-GPU `58C` `oa = ob ⇒ a_∞ = 0` Conservation Audit & Full Oracle Verification (`[实测]`)

### 8.1 On-GPU `58C` Conservation Law (`V10_FLAG_AUDIT_AINF`, Zero Overhead in Release Path)

| Audited Suite | Terms Covered | `58C` Queries Audited (`B1` / `B2`) | Violations | Leaks / `BetaQuery` |
|---|---|---:|---:|---|
| **Group D Titans + E4 `tests` Corpus** (`E7 ORIG+58C`) | 13 titans + 538 `tests` | `16,402` / `16,433` | **0** | `0` / `0` |
| **Group E `Tower1` (`I`, `K_I`, `C2C2`)** (`E7 58C-TOWER`) | `1,449 + 25,146 + 67,294` | `93,889` / `93,889` | **0** | `0` / `0` |
| **Group F Killer Cantor & 56D** (`F-AUDIT`) | 32 terms | `4,885` / `4,885` | **0** | `0` / `0` |
| **Group G Sprint 58B/58D Crucible** (`G-58C`) | 19 terms | `2,138` / `2,138` | **0** | `0` / `0` |
| **Group H Sprint 61B/61C/61D/61E Singularity** (`H-61`) | 30 terms | `6,720` / `6,744` | **0** | `0` / `0` |
| **GRAND TOTAL (`58C` `oa = ob ⇒ a_∞ = 0`)** | **635 GPU runs** | **`124,034` / `124,089`** | **0 (`0.000%`)** | **`0` / `0`** |

### 8.2 Full On-GPU Verification & Oracle Suite Summary (`E1, E2, E5, E6a, E6b, E7, F, G, H`)

- **E1 `Cut64` GPU Exhaustive Test**: `3,969` pairs (`1,675` eq / `2,294` ne), **`0` mismatches**, `0` leaks.
- **E2 Unconditional `DoubleConj_m(8)` Ablation**: `4,317.28 ms` (`10,526.40M` cyc; `1.0015×` cyc vs `v10`'s `10,542.71M`), `BetaQuery = 0`, `Par = OK`, `0` leaks.
- **E5 `RangeTable_DAG` Direct Exact-`BitSlp` Oracle Audit (13 terms)**: `3,982` checks, **`0` mismatches**, `0` leaks.
- **E6a On-GPU Fixed-Slab `JumpRope` `FibWord(100..1000)`**: `20 / 20` consecutive `pop1` (`maxH = 10`), `2,732` jumps saving `191,368` hops; `FibWord(1000)` (`694` bits, `209` dec digits): **`74.25×` `pop1` speedup** and **`94.48×` `popHalf` speedup**, `0` leaks.
- **E6b On-GPU `DagJumpNode` (32B) + 8B `RtHeadSlot` Test**: `1.53 ms`, `deepH = 60`, `14` probes (`0` mm), `34` `dag_ljumps`, `24` `sym_mask` stacks (`0` pre/post-reset mm, `10` fast-rejects), `0` leaks.
- **E7 `orig_fast_comm` + `dup_ann` Exact `BitSlp` Oracle Audit**: `19,337` audited (`oFC = 3,294 / 3,684 = 89.41%` across 13 titans + `538 / 538` `tests`), **`0` mismatches**, `0` leaks.
- **Combined On-GPU Exact `BitSlp` + Origin Oracles (`B2`)**: `3,969 (E1) + 3,982 (E5) + 19,337 (E7) + 8,596 (F) + 4,284 (G) + 14,000 (H) =` **`54,168` exact oracle checks, `0` mismatches**!

---

## 9. Honest Trade-Offs & Engineering Disclosures

1. **`RangeTable_DAG`-First vs `Cut64`-First Trade-Off on Tiny Shallow Terms**: Placing `RangeTable_DAG` directly ahead of `Cut64` in `step_pair` eliminated `44k+` failed 64-node `Cut64` tree walks on `Tower1` (delivering **`+13.64% / +8.22% / +6.82%` on `Tower1(I / K_I / C2C2)`**, `+6.02%` on `Omega(100k)`, and `+3.48%` across the entire 100-term + 538-`tests` grand suite). As an explicit, measured trade-off, 14 small/shallow terms where `v10`'s `Cut64` previously succeeded lock-free before touching `rt_lock` showed small `< 4%` cycle increases: `C2_C2->C4` (`0.9629×`, `+0.10M` cyc), 4 tiny `Group E` witnesses (`DRD_abelian 0.9804×`, `M0_dir_cex 0.9620×`, `C2_C2_C2 0.9926×`, `SelfApp_Dup 0.9888×`, totaling `+0.93M` cyc), `SharedNestSq_UA_k1..4,6..9` (`0.9689×–0.9947×`, totaling `+4.5M` cyc across 8 small runs), `utG_hybrid` (`0.9532×`, `+0.19M` cyc), `SqC2_Cant(1,1)` (`0.9944×`), and `utEqExp_H2_comm3` (`0.9812×`). An experimental depth-gated `Cut64` (`depth <= 5`) pre-check was also benchmarked and rejected because its 3 extra global `L1RopeSlot` loads on every `Dup`-`Dup` pair cost `406M` SM cycles on Group D and `51M` on `Tower1` for negligible benefit on `SharedNestSq_UA`.
2. **`SqAltF0F1(5)` (`h = 69`) Noise Floor (`0.9981×`)**: On `SqAltF0F1(5)`, `v11` measured `19,848.41M` cycles (`B1=19,879.1M / B2=19,817.8M`) vs `v10`'s `19,811.25M` (`A1=19,876.8M / A2=19,745.7M`) — a `-0.19%` difference strictly inside the `±0.33%` run-to-run schedule variance of `v10` itself, while `SqAltF0F1(1..4)` all improved (`1.0046×–1.0317×`) and `Comm4_Sq(2)` (`4,456.85M`, `1.0065×`) beat `v10`, `v0.9`, and historical `v0.8` (`4,490.3M`).
3. **`rt_lookup_zero_chain` Hit Counter vs Fast-Reject Benefit**: `rt_zero_lookup_hits` (`diag_rt_zero_hits`) records `0` across Groups D–H because `eval_at` populates `zero_eval_memo` on first `[0]` traversal before `RTF_EVAL` populates `rt_heads` for the same subword. The real `61F` GPU speedup on `[0]` lookups comes from the inlined 1-load `rt_head_probe_zero` bit-32 fast-reject (`(hd.raw & (1ULL << 32)) == 0ULL`) and skipping `DagRopeSlot` / `canon_parent` global loads on every `zero_eval_memo` miss.
4. **Concurrent Warp Schedule Variance (`124,034` vs `124,089` `58C` Audits)**: Multi-lane wavefront scheduling causes tiny commit-order variance on bounded non-terminating terms (`H5` `ZeroC4e1/e2` and `IterMyc_n4e1` stop cleanly at the wavefront crossing `max_commits`, e.g., `u = 1503..1521` / `2502..2520`, and `E7` `D(D)_2k`), producing `124,034` (`B1`) vs `124,089` (`B2`) `58C` checks — all with identical normal forms on every halting term, `0` leaks, `BetaQuery = 0`, and `0` violations across every leg.

---

## 10. One-Command Rebuild & Verification

- **Source Directory**: [`engines/in4in_cuda_v11/`](../engines/in4in_cuda_v11/) — Clean `nvcc 12.8` (`sm_89`) CUDA `v11` source (10 source/script files + telemetry JSON, `0` warnings, `LOCAL: 0`, `+0/+0 B` spills on `k_in4in_full_device_reduce`, `-48 B` spill stores on `k_test_jumprope_fibword_gpu`).
- **Official RTX 4080 JSON Telemetry**: [`engines/in4in_cuda_v11/rtx4080_v11_results.json`](../engines/in4in_cuda_v11/rtx4080_v11_results.json)
- **Clean One-Command Rebuild & Verification** (Windows + RTX 4080 / `sm_89`):
  ```powershell
  .\engines\in4in_cuda_v11\build_and_run.ps1
  ```
