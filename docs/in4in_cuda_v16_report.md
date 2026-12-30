# Sprint 69–70 GPU Flagship Report — `in4in_cuda_v16` on RTX 4080 (`sm_89`): Direct `v14 → v15 → v16` Upgrade (`P0_R1` Double-Squeeze + `70B1` High-Ray Oracle & `d_max = 1` `Ψ` + `69G3` `FixedGermJump` + Highway #5 `PieceSLP` + `68C2` `JumpPowDetLC` + Highway #6 `BandSLP` + Groups `L` & `M`)

> **Candidate**: `s8s10-cdd101` (Candidate 101) — Sprint 69 Track **69F2 (`v15`)** $\longrightarrow$ Sprint 70 Track **70J1 (`v16`)**  
> **Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (`SM 8.9`, 58 SMs, 11.99 GiB GDDR6 VRAM, 432.0 GB/s peak DRAM BW, 48 MiB L2, ~2.45 GHz boost)  
> **Toolchain**: CUDA 12.8 (`nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"`)  
> **Packaged Artifacts**:
> - Source directory: [`engines/in4in_cuda_v16/`](../engines/in4in_cuda_v16/) (12-file `.cu`/`.cuh`/`.hpp` layout + [`build_and_run.ps1`](../engines/in4in_cuda_v16/build_and_run.ps1))
> - Compiler & `cuobjdump` Resource Log (`LOCAL: 0` across all `14/14` kernels): [`engines/in4in_cuda_v16/ptxas_v16.log`](../engines/in4in_cuda_v16/ptxas_v16.log)
> - Full-Suite Telemetry (`Groups A..M + uni_tower2 50/50`): [`engines/in4in_cuda_v16/v16_cuda_bench_results.json`](../engines/in4in_cuda_v16/v16_cuda_bench_results.json)
> - Locked Back-to-Back A/B Telemetry (`v15` vs `v16`): `ab_v15_*.json` & `ab_v16_*.json` inside [`engines/in4in_cuda_v16/`](../engines/in4in_cuda_v16/)

---

## 1. Executive Summary & Direct `v14 → v15 (69F2) → v16 (70J1)` Upgrade Ledger (`[实测]`)

In `v4.38`, the flagship RTX 4080 CUDA engine upgrades directly from `v14` (packaged in `v4.36`) through **`v15` (`69F2`)** to **`in4in_cuda_v16` (`70J1`)**, which is a strict algebraic and benchmark superset incorporating **ALL** `v15` (`Group L`) and `v16` (`Group M`) GPU kernels (`14 / 14` kernels `LOCAL: 0`, `0` compiler warnings, `+0 B` bloat on all `26 / 26` existing ABI & Engine PODs, **`ALL PASS`** across **Groups `A..M + uni_tower2 50/50`**):

### 1.1 Intermediate Milestone Summary — `69F2` (`in4in_cuda_v15`, Superseded & Included in `v16`)
- **Group L1a (`in4in_highway5_device.cuh`, `k_test_highway5_pieceslp_gpu`)**: First native on-GPU Highway #5 Multi-Nonterminal `PieceSLP` solver (**`35 / 35 PASS`**, `0` leaks): solves `ThueMorseCombDAG(50)` (`2^{50}` bumps in `80.3 ms`, `23.98×` @ `k=8`), `SignedBflwCombDAG(50)` (`33.6 ms`, `52.01×` @ `k=8`), `FibCombDAG(74)` (**`2.11 × 10^{15}` bumps** in `74.7 ms`, `36.04×` @ `k=12`), and `SS_AltCasc_DAG(4..7)`.
- **Group L1b (Live Closed-UTLC 5-Breaker Suite)**: **`21 / 21 PASS`**, `100%` zero-`BitSlp` (`pkB = 0`, `bQ = 0`, `IO = 0`, 4-way audit `0` mm).
- **Group L2 (`in4in_jumppow_device.cuh`, `k_test_jumppow_detlc_gpu`)**: First native on-GPU `68C2` 4-way binary-lifting `JumpPowDetLC` (**`7 / 7 PASS`**, `0` leaks): `PowExpTower(10)` (`2^{1024}` bits) in `3` hops (`0.199 ms`), `Fib(100) ++ 0 ++ 1^{2^{64}}` strips `2^{64}` trailing ones in `2` hops (`0.213 ms`), `SameBasePow(2^{64}, 2^{64}-1)` LCP in `2 / 3` steps (`0.013 ms`).
- **Pillar 3 Stack & L2-Occupancy Overhaul**: Outlined `detlc_lcp_topdown` (`24,724 B → 0 B` spills), `try_orb_lead0_jump_cold`, and `FixesGeOne` cold paths, trimming `k_in4in_full_device_reduce` stack by **`-4,080 B`** (`37,376 → 33,296 B`) and `k_in4in_demand_walk_reduce` by **`-2,656 B`** (`37,200 → 34,544 B`), slashing **Groups F..J audited runtime by `1.2411×` (`-10.48 s`!)** (`Group H` **`1.2949×`**) and setting a new RTX 4080 `uni_tower2 50/50` record of **`123.25 s`** on **11 SMs** (`-4 SMs` / `-1.96 GiB` VRAM vs `v14`'s `134.24 s` on 15 SMs).

### 1.2 Flagship `in4in_cuda_v16` (`70J1`) Hard-Gate Scorecard (`[实测]`)

| Hard Gate / Pillar Metric | Requirement | `in4in_cuda_v16` Measured `[实测]` | Status |
| :--- | :--- | :--- | :---: |
| Build Warnings (`nvcc` + PTXAS + MSVC `/W4 /EHsc`) | `0` warnings | **`0` warnings** (`BUILD_RC=0`, `WARN_ERR_COUNT=0`) | **PASS** |
| Kernel Local Memory (`cuobjdump --dump-resource-usage`) | `LOCAL: 0` across ALL kernels | **`LOCAL: 0` across all 14 / 14 CUDA kernels** | **PASS** |
| Existing ABI & Engine POD Sizes vs `v14`/`v15` | `+0 B` on all 12 ABI + 14 Engine PODs | **`+0 B`** (`L0=32B .. RtHead=8B`, `RwNode=16B .. JumpBlk=128B`) + **`L0PotSlot=8B`** sidecar | **PASS** |
| `k_in4in_full_device_reduce` (`SL=false`) Stack & SMEM | `SHARED <= 32,768 B`, `LOCAL: 0` | `STACK: 33,328 B` (`-4,048 B` vs `v14`, `+32 B` vs `v15`), **`SHARED: 31,936 B`**, **`LOCAL: 0`** | **PASS** |
| `k_in4in_demand_walk_reduce` (`SL=true`) Stack & SMEM | Zero `PotTrack`/`P0_R1` code in `SL=true`, `LOCAL: 0` | `STACK: 34,560 B` (`-2,640 B` vs `v14`, `+16 B` vs `v15`), **`SHARED: 17,704 B`**, **`LOCAL: 0`** | **PASS** |
| Full Suite (`Groups A..M + uni_tower2 50/50`) | `all_passed == true`, `0` leaks, `0` `BetaQuery` | **`ALL PASS` (`EXIT=0`)**, `total_v16_beta_queries = 0`, `0` leaks, `0` mismatches | **PASS** |
| Conservation Audits (`PotBandOK`, `58C a_inf`, `63B/63C`) | `0` violations across every group | **`213,536` `PotBandOK` (`viol=0`)**, **`2,589,605` `58C` (`viol=0`)**, **`923` `63B/63C` (`viol=0`)** | **PASS** |
| **Upgrade 1 — Group M1 (`70C1` `O(1)` `P0_R1` Double-Squeeze)** | 18-term suite, `0` `PotBandOK` viol, `0` oracle mm | **`18 / 18 PASS`**, `phi0=2`, `+R1=11`, `OpenBox2Lam_v3(k=3)` `W: 2→1` (`rtEv -16.4%`), `Strad2_OpenBox(k=3)` `rtEv -16.1%`, `1,498` GC audits (`mm=0`) | **PASS** |
| **Upgrade 2 — Group M2 (`70B1` High-Ray Oracle & `d_max=1` `Ψ`)** | M2a kernel + M2b 8-term live NB/BF suite | **M2a `PASS`** (`73/96` O(1) hits **`33.58×`**; `8×8` `Ψ` matrix `0` mm **`25,459.7×`**); **M2b `8/8 PASS`** (`pot0=392, R1=40`, `L1 hrO1=981`, `potViol=0`) | **PASS** |
| **Upgrade 3 — Group M3 (`69G3` `FixedGermJump` + H6 `BandSLP`)** | M3a 5 FGJ + 15 H6 (`k=1..64`) + M3b `dpn_f9_v5/v9` | **FGJ `5/5 OK`** (**`2,504×–55,221×`**; `2^{30}` in `0.16 ms`); **H6 `15/15 OK`** (**`51.65×`** @ `k=8`, **`2^{64}` bands in `8.1 ms`**); **M3b `2/2 PASS`** (`dpn_f9_v9` live `fgj=2`, `audMM=(0,0,0,0)`) | **PASS** |
| Full `v15` Preservation (`Group L`) & `uni_tower2 50/50` | `L1a 35/35`, `L1b 21/21`, `L2 7/7`, `uni_tower2 50/50` | **`ALL PASS`**, `K2` **`1.0225×`** & `K4` **`1.0109×`** vs `v15`, `uni_tower2 50/50` **`124.91 s`** (`11 SMs`, **`1.075×`** vs `v14`'s `134.24 s`, `+0 B` VRAM!) | **PASS** |

---

## 2. ABI / Engine POD Audit & `cuobjdump --dump-resource-usage` (`14 / 14` Kernels, `LOCAL: 0`) `[实测]`

### 2.1 Compact Cache-Aligned POD Layout (`+0 B` on All 26 Existing Structs)
- **12 Core ABI PODs (`+0 B` vs `v14`/`v15`)**: `L0Slot=32B`, `L0BkSlot=32B`, `IOMsg=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `CancelSlot=64B`, `OrbitSlot=64B`, `RtHeadSlot=8B`.
- **14 Existing Engine PODs (`+0 B` vs `v14`/`v15`)**: `RwNode=16B`, `RwAff=32B`, `DagRope=64B`, `DagJump=32B`, `RtHead=8B`, `RtRec=32B`, `EqMemo=64B`, `ZeroEval=16B`, `K1Memo=32B`, `WordOrd=16B`, `L0Rw=8B`, `L0BkRw=32B`, `JumpHdr=8B`, `JumpBlk=128B`.
- **1 New Sidecar POD (`v16`)**: `L0PotSlot = 8 B` (`uint16_t p[3]; uint16_t src;`) stored in auxiliary array `d_l0_pots`. Whenever `alloc_dw_extra == true` (`uni_tower2` `SL=true` Demand-Walk), `d_l0_pots = nullptr` (`+0 B` VRAM overhead on `uni_tower2 50/50`) and every `PotTrack` / `P0_R1` branch is compile-time elided via `if constexpr (!SL)`.

### 2.2 `cuobjdump --dump-resource-usage` (`sm_89`): `v14` (10) → `v15` (12) → `v16` (14 Kernels, `LOCAL: 0`)
Extracted verbatim from [`engines/in4in_cuda_v16/ptxas_v16.log`](../engines/in4in_cuda_v16/ptxas_v16.log):

| Kernel Name (`sm_89`) | `v14` (`REG / STACK / SHARED / LOCAL`) | `v15` (`REG / STACK / SHARED / LOCAL`) | **`v16` (`REG / STACK / SHARED / LOCAL`)** |
| :--- | :---: | :---: | :---: |
| `k_in4in_full_device_reduce` (`SL=false`) | `255 / 37,376 / 31,104 / 0` | `255 / 33,296 / 31,104 / 0` | **`255 / 33,328 / 31,936 / 0`** (`-4,048 B` vs `v14`) |
| `k_in4in_demand_walk_reduce` (`SL=true`) | `255 / 37,200 / 17,616 / 0` | `255 / 34,544 / 17,616 / 0` | **`255 / 34,560 / 17,704 / 0`** (`-2,640 B` vs `v14`) |
| `k_test_highway4_comb_orbit_gpu` | `255 / 39,648 / 416 / 0` | `255 / 36,992 / 416 / 0` | **`255 / 37,008 / 416 / 0`** |
| `k_test_cut64_soundness_gpu` | `255 / 33,888 / 1,576 / 0` | `255 / 31,248 / 1,576 / 0` | **`255 / 31,280 / 1,600 / 0`** |
| `k_test_detlc_lcp_topdown_gpu` | `255 / 28,448 / 576 / 0` | `255 / 26,592 / 576 / 0` | **`255 / 26,624 / 576 / 0`** |
| `k_test_jumprope_fibword_gpu` | `255 / 23,144 / 424 / 0` | `255 / 23,144 / 424 / 0` | **`255 / 23,152 / 448 / 0`** |
| `k_test_dag_jumprope_symmask_gpu` | `255 / 976 / 16,448 / 0` | `255 / 976 / 16,448 / 0` | **`255 / 1,056 / 16,464 / 0`** |
| `k_in4in_batched_eal_gpu` | `40 / 272 / 0 / 0` | `40 / 272 / 0 / 0` | **`40 / 272 / 0 / 0`** |
| `k_in4in_omega_coalesced_gpu` | `40 / 128 / 0 / 0` | `40 / 128 / 0 / 0` | **`40 / 128 / 0 / 0`** |
| `k_in4in_allocator_coalescing_bench` | `56 / 0 / 64 / 0` | `56 / 0 / 64 / 0` | **`56 / 0 / 64 / 0`** |
| `k_test_highway5_pieceslp_gpu` *(added `v15`)* | — | `255 / 36,208 / 0 / 0` | **`255 / 36,256 / 0 / 0`** |
| `k_test_jumppow_detlc_gpu` *(added `v15`)* | — | `255 / 23,920 / 0 / 0` | **`255 / 23,952 / 0 / 0`** |
| **NEW** `k_test_highray_and_depth1_gpu` *(`v16`)* | — | — | **`255 / 32,944 / 0 / 0`** |
| **NEW** `k_test_highway6_bandslp_gpu` *(`v16`)* | — | — | **`255 / 34,144 / 0 / 0`** |

---

## 3. Group M (`--bench-sprint70`) Highlights: `P0_R1` + High-Ray Oracle + `FixedGermJump` + Highway #6 `BandSLP` (`[实测]`)

### 3.1 Group M1 — `70C1` `O(1)` Metadata-Only `P0_R1` Double-Squeeze (`18 / 18 PASS`, `0` `PotBandOK` Violations)
- Zero-drift integer port potential `φ(p)` preserved across all 10 `BF`/`NB` rules (`in4in_l0_kernel.cuh`), coupled with bottom-up `R_ub(w)` (`l1.ts(w)`): collapses `φ(a) = 0 ∨ R_ub(w) ≤ r_bud` free-end wires in `O(1)` arithmetic to `x_0^{φ(b) - φ(a)}`.
- **`18 / 18 PASS`**, `1,498` GC oracle audits (`0` mm), **`213,536`** cumulative `PotBandOK` checks across Group M (**`0` violations**), cutting `OpenBox2Lam_v3(k=3)` `W_table: 2 → 1` (`-50%`, `rtEv: 122 → 102`, `-16.4%`) and `Strad2_OpenBox(k=3)` `rtEv: 112 → 94` (`-16.1%`) even atop GPU `CoalescedO1` + `RangeTable_DAG` + `OrigFastComm`, with live `φ = 0` collapses firing on `AppTop_C22BUMP_D` and `AppTop_D_S509_BUMP`.

### 3.2 Group M2 — `70B1` `O(1)` High-Ray Wire Oracle & `d_max = 1` Complete `Ψ`-Coboundary (`PASS` + `8 / 8 PASS`)
- **M2a (`k_test_highray_and_depth1_gpu`, `13.46 ms`, `0` leaks)**:
  - `O(1)` High-Ray Wire Oracle (`24` multi-depth wires × `4` pts): **`73 / 96` `O(1)` hits (`100%` of high-ray & boundary)**, **`0` mismatches**, `23,723` vs `796,685` GPU cycles (**`33.58×` speedup**).
  - `d_max = 1` `Ψ`-Coboundary `8×8` `PN` sign-collapse matrix: **`64 / 64` (`0` mismatches)**, `280` vs `7,128,713` GPU cycles (**`25,459.69×` speedup**), plus `7/7` `theorem_bfBridge_psi` and `16/16` `theorem_lnWeight_psi` exact closure checks (`0` mm).
- **M2b (`8 / 8 PASS` Live `NB`+`BF` Oracle Suite)**: `45,846` `PotBandOK` checks (`0` violations across BOTH `BF` and `NB`!), `pot0 = 392` (`100%` on `Depth1_Omega(2000)` `334` hits, `T3_T3`, `T4_T4`), `R1 = 40` (`67.9%–79.2%` `NB` `LA` `O(1)` on `CascUTLC_BF`, `OpenBox2Lam_v3`, `TinyChurchBF`), and `981` live L1 `HighRay O(1)` hits.

### 3.3 Group M3 — `69G3` `DetLC` `FixedGermJump` + Highway #6 `BandSLP` (`k = 1..64`) + Live STR=7 Champions (`[实测]`)

#### M3a Part 1: On-GPU `69G3` `FixedGermJump` (`5 / 5 OK`, `0` Leaks)

| `69G3` `FixedGermJump` Witness | `rem` (`k`) | Jumps | Steps Skipped | `FixedGermJump` Cycles (`~ms` @ 2.45 GHz) | Naive `O(rem)` Cycles | **Speedup vs Naive** | Parity |
| :--- | ---: | :---: | ---: | ---: | ---: | :---: | :---: |
| **`ContractCell(65536)`** | `65,536` | `1` | `65,535` | `349,818` (`0.143 ms`) | `16,082,701,770` (`6.56 s`) | **`45,974.48×`** | **OK / OK** |
| **`ContractCell(2^{30})`** | **`1,073,741,824`** | **`1`** | **`1,073,741,823`** | **`398,496` (`0.163 ms`)** | *(~30 hrs)* | **`∞`** | **OK / —** |
| **`ExpandCell(65536)`** | `65,536` | `1` | `65,535` | `3,915,282` (`1.60 ms`) | `18,673,926,670` (`7.62 s`) | **`4,769.50×`** | **OK / OK** |
| **`NegRay_d-3(65536)`** | `65,536` | `1` | `65,534` | `48,430` (`0.020 ms`) | `121,245,127` (`49.5 ms`) | **`2,503.51×`** | **OK / OK** |
| **`ZeroRay_dz+2(65536)`** | `65,536` | `1` | `65,535` | `251,071` (`0.102 ms`) | `13,864,339,289` (`5.66 s`) | **`55,220.79×`** | **OK / OK** |

#### M3a Part 2: On-GPU Highway #6 `BandSLP` `OpenBoxLiftTower(k = 1..64)` (`15 / 15 OK`, `0` Leaks)

| `k` | SLP Gates | Lifted Non-Unit Bands (`2^k`) | `H6` Ops | `H6` GPU Cycles (`~ms`) | Flat `v15` `L1Rope` (Steps / Cycles) | **Speedup vs `v15`** | Oracle / Flat / 3×SQ |
| :---: | :---: | ---: | :---: | ---: | :---: | :---: | :---: |
| `4` | `9` | `16` | `21` | `235,476` (`0.096 ms`) | `437` / `2,384,561` | **`10.13×`** | OK / OK / OK |
| `6` | `13` | `64` | `29` | `440,579` (`0.180 ms`) | `1,767` / `18,881,351` | **`42.86×`** | OK / OK / OK |
| **`8`** | `17` | **`256`** | **`37`** | **`902,777` (`0.368 ms`)** | `7,790` / `46,626,594` | **`51.65×`** | **OK / OK / OK** |
| `24` | `49` | `16,777,216` | `101` | `3,394,051` (`1.385 ms`) | EXPONENTIAL | `∞` | OK / — / OK |
| `40` | `81` | `1,099,511,627,776` | `165` | `8,247,811` (`3.366 ms`) | EXPONENTIAL | `∞` | OK / — / OK |
| **`64`** | **`129`** | **`2^{64} = 18,446,744,073,709,551,616`** | **`261`** | **`19,938,509` (`8.138 ms`)** | EXPONENTIAL | **`∞`** | **OK / — / OK** |

#### M3b: Live GPU STR=7 Champions (`2 / 2 PASS`)
- **`dpn_f9_v5`** (`ast=257, d_max=23, u=650`): `66.08 ms` (`160.96M` cyc), `W = 6/6`, `pkB = 0`, `bQ = 0`, `IO = 0`, `4,380` `PotBandOK` (`0` viol), 4-way audit `(0,0,0,0)`.
- **`dpn_f9_v9`** (`ast=294, d_max=28, u=950`): `93.09 ms` (`226.81M` cyc), `W = 6/6`, `pkB = 0`, `bQ = 0`, `IO = 0`, live `FGJ = 2 (6 skipped)`, `ConjPow = 2`, `6,425` `PotBandOK` (`0` viol), 4-way audit `(0,0,0,0)`.

---

## 4. Full-Suite End-to-End Verification (`Groups A..M + uni_tower2 50/50`) & Locked A/B (`v15` vs `v16`) `[实测]`

Recorded in [`engines/in4in_cuda_v16/v16_cuda_bench_results.json`](../engines/in4in_cuda_v16/v16_cuda_bench_results.json) (`9m 15s` continuous run, `EXIT=0`, `all_passed = true`):
- **Group A (Warp 128B Allocator)**: `4,975.05 ms` → **`46.42 ms` (`107.18×` speedup, `100.0%` coal, `0` leaks)**.
- **Group B (Batched `Omega` `65,536 × 1k`)**: **`35.72 ms`**, **`1.835 GIPS`**, **`822.3 GB/s`**, **`100.0%` coal**.
- **Group C (`tests_eal` `532/532`)**: `65,536` nets Bucket+128B = **`5.61 ms`**, **`0.576 GIPS`**, `100.0%` coal.
- **Group D (`34` Non-EAL Titans)**: **`34 / 34 PASS`**, `18,909.89 ms` (`44.86G` cyc), `bQ = 0`, `0` leaks.
- **Groups E..J (`E1..E7` + `125` Adversarial Terms)**: `E1 Cut64` `3,969/3,969`, `E4 tests` `538/538`, `E6 FibWord(1000)` `63.13×`/`98.83×`, `E7` `19,336` orig + `110,321` `58C` (`0` mm/viol), `Groups F..J` **`125 / 125 PASS`** (`0` leaks/viol).
- **Group K (Sprint 68)**: `K1 LCP` (`120.86 ms`, `256/256`, `0` allocs) + `K2 H4Comb` (`k=50`, `1.0225×` vs `v15`) + `K3 FixesGeOne` (`18/18`) + `K4 CascUTLC_BF` (`20/20`, `1.0109×` vs `v15`) = **`ALL PASS`**.
- **Group L (Sprint 69)**: `L1a PieceSLP` (`35/35`, `1,614.66 ms`, up to `2.11 × 10^{15}` bumps) + `L1b Closed-UTLC` (`21/21`, `pkB = 0`) + `L2 68C2 JumpPowDetLC` (`7/7`, `214.11 ms`) = **`ALL PASS`**.
- **Group M (Sprint 70)**: `M1` (`18/18`) + `M2a` (`33.58×` / `25,459.7×`) + `M2b` (`8/8`) + `M3a` (`5/5 FGJ` + `15/15 H6` to `2^{64}`) + `M3b` (`2/2`) = **`ALL PASS`**.
- **`uni_tower2 50/50` (`11 SMs`, `+0 B` VRAM vs `v15`, `-1.96 GiB` vs `v14`)**: **`50 / 50 EXACT BLC PARITY`** in **`124,914.20 ms` (`124.91 s`, `1.075×` faster than `v14`'s `134.24 s` on 15 SMs; `0.986×` back-to-back vs `v15` `123.44 s`)**, `u = 29,369,050`, `rtH = 8,826,053`, `W = 29/29`, `bQ = 0`, `IO = 0`, `0` leaks.
- **Grand Conservation Totals**: `total_v16_beta_queries = 0`, **`PotBandOK = 213,536 [viol = 0]`**, **`58C a_inf = 2,589,605 [viol = 0]`**, **`63B/63C = 923 [viol = 0]`**.

---

## 5. Exact Reproducibility Command (Windows + RTX 4080 / `SM 8.9`)

```powershell
.\engines\in4in_cuda_v16\build_and_run.ps1
```
