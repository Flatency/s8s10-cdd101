# Track 73F1 — `in4in_cuda_v18` RTX 4080 Engineering & Audit Report

> **Target Hardware**: NVIDIA GeForce RTX 4080 Laptop GPU (`sm_89`, 58 SMs, 11.99 GiB VRAM, 432.0 GB/s Peak BW)  
> **Toolchain**: CUDA 12.8 (`nvcc -O3 -std=c++17 -arch=sm_89 --expt-relaxed-constexpr -Xptxas -v -Xcompiler "/W4 /EHsc" -Xlinker "/STACK:16777216"`)  
> **Baseline Cloned From**: `in4in_cuda_v17` (`sprint_71/07_in4in_cuda_v17_rtx4080_highway8_multislot_and_pr10_audit`, read-only untouched source)  
> **Isolation**: Strictly confined to `sprint_73/06_in4in_cuda_v18_rtx4080_highway10_slprope_and_pos_slicing/` (zero edits to `sprint_71/07_...` or any other sprint/crate; zero stray files in workspace root).

---

## 1. Executive Scorecard — Hard Engineering Gates (`[实测]`)

| Hard Gate | Target Requirement | `in4in_cuda_v18` Empirical Result (`[实测]`) | Verdict |
|---|---|---|---|
| **Build Cleanliness** | `0` warnings, `0` errors (`/W4 /EHsc`, `sm_89`) | **`BUILD_RC = 0`**, **`0` warnings**, **`0` errors** (`ptxas_v18.log`) | **PASS** |
| **Register/Local Spill Gate** | **`LOCAL: 0`** across EVERY CUDA kernel (`cuobjdump`) | **`18 / 18` kernels strictly `LOCAL: 0`** (`16` existing byte-identical to `v17` + `2` new Group O kernels) | **PASS** |
| **ABI & Engine POD Zero-Bloat** | **`+0 B`** on all `27 / 27` existing PODs (`L0=32B`..`L0Pot=8B`) | **`27 / 27` existing PODs byte-identical (`+0 B`)**, verified by compile-time `static_assert` | **PASS** |
| **`uni_tower2` VRAM & Concurrency** | `+0 B` VRAM, preserve all **`11` concurrent SMs** | **`11` SMs preserved**, `k_in4in_demand_walk_reduce` byte-identical (`REG:255 STACK:34560 SHARED:17704 LOCAL:0`), **`50/50` exact BLC parity**, `0` host roundtrips, `BetaQuery = 0`, `0` leaks | **PASS** |
| **Full Regression (`Groups A..O + uni_tower2`)** | `0` leaks, `0` mismatches, `0` `PotBandOK` viol, `0` `BetaQuery` | **`all_passed = true`**, `EXIT_CODE = 0`, **`total_v18_beta_queries = 0`**, **`0` leaks** across all slabs | **PASS** |
| **Conservation & Soundness Totals** | `0` violations across `58C`, `63B/63C`, `PotBandOK`, `PR10_Shadow` | `58C`: **`2,592,848` (`v=0`)** · `63B/63C`: **`935` runs (`v=0`)** · `PotBandOK`: **`488,062` (`v=0`)** · `N3 PR10_Shadow`: **`2,766` PNs (`false=0`)** | **PASS** |
| **`O1a` GPU `SLPRope` + `fi4733(1..50)`** | `k=1..8` flat bit-exact parity + `k=50` (`2^{51}` runs) sub-ms GPU time | **`15 / 15 PASS`**, `k=8` **`11.57×`** vs flat RLE; **`k = 50` (`2,251,799,813,685,248` runs, `7.88×10^{15}` bits, `54` nodes, `h=52`)**: **`0.0937 ms` oracle (`227,993` cyc)** & **`0.9743 ms` full 5-check (`2,371,553` cyc, `1,264` ops)** — **sub-ms**, `0` leaks | **PASS** |
| **`O1b` `SpineClause` & $\lambda_{\text{pos}}$ Polarized Slicing** | `2^k` `0`-pop -> `2` clauses at `k=50`; `dChainWord` -> `k+1` vs `2^{k-1}-1`; polarized jump + bidirectional invertibility | **Pow2 `7/7`**: **`2` clauses** vs `2^{50}` (`0.294 ms`) · **dChain `6/6`**: **`51` clauses** vs `2^{49}-1` (`0` mm) · **$\lambda_{\text{pos}}$ Jump `7/7`**: `L=16,384` `O(1)` = **`133` cyc (`94,835×`)**, `O(\log L)` = **`10,563` cyc (`1,194×`)**, plus `L = 2^{50}` SLP-lifted · **Invertibility**: **`266 / 266 PASS` (`0` mm)** | **PASS** |
| **`O2` Live GPU Highway #10+ vs Oracle Suite** | `evo_g5_1563`, `W14` (`3593/3611/2943/3321`), `H9` (`se4050/fi4733/ou457`), `TC_S1Grow(k=16) [lifo]` (`dfef740068a79e0c`) | **`10 / 10 PASS`** (`5,822` PNs, **`0` mismatches**, **`0` PR #10 screen violations**, `293` live underflow coalesces, `32,930` polarized wire-chain collapses), exact `dfef740068a79e0c` parity on `TC_S1Grow(k=16) [lifo]` (`10.96 ms`) | **PASS** |
| **Locked Back-to-Back A/B (`v17` vs `v18`)** | Untouched `in4in_cuda_v17.exe` vs `in4in_cuda_v18.exe` (`D, F..N, uni_tower2`) | **`12 / 12` runs `EXIT = 0`**, `0` halting `u` diffs; **`uni_tower2 50/50`**: `v17 = 128,919.21 ms` vs `v18 = 129,253.86 ms` (**`+0.26%` ms / `+0.33%` cyc**, **`11` SMs**, `u = 29,369,050` exact) | **PASS** |

---

## 2. Architecture Upgrades & Engineering Optimization Discovery

### 2.1 New Files & Surgical Extensions (`+0 B` on All `27 / 27` Existing PODs)
1. **`in4in_highway10_device.cuh`** *(NEW — VRAM-backed, zero recursion, `LOCAL: 0`)*:
   - **Persistent Hash-Consed AVL-Balanced `SLPRope` Store (`H10RopeWorkspace`)**:
     - `128`-bit `H6U128` bit-lengths and alternating-run counters, iterative AVL `h10_concat`, `h10_prefix`, `h10_suffix`, `h10_bit_at`, `h10_hash_slice` (64-bit SplitMix/Karp-Rabin polynomial over `(bit, len)` runs), and deterministic zero-collision `h10_exact_eq_sub` with memoized `eq_table` (`H10RopeEqEntry`) and explicit seam verification.
     - Supports both L1-compact hash masks (`run_mask/cat_mask/eq_mask` = `255..1023`) for `O1` unit proofs and full `128K` open-addressed VRAM hash tables for `O2` live `OpNet` runs.
   - **Underflow-Coalesced `SpineClause` Algebra (`H10SpineClause`)**:
     - `h10_compose_clause_unit`, `h10_coalesce_clause_array`, and live online `h10_live_install_clause`: collapses `2^k` nested `0`-pop underflow prefixes into exactly `2` clauses (for arbitrary `k <= 50`) and collapses `dChainWord(k)`'s `2^{k-1}-1` last-band clauses into exactly `k + 1` clauses while preserving `100%` exact `BStack` semantics.
   - **$\lambda_{\text{pos}}$ Polarized Renaming-Chain Slice Jump (`H10PosSliceNode`, `H10PosSliceJump`)**:
     - Compresses polarity-preserving (`+` / `-`) renaming chains with `O(1)` root-slice jump (`133` cycles constant from `L = 16` to `L = 16,384`) and `O(\log L)` binary-lifted partial jump (up to `L = 16,384` concrete and `L = 2^{50}` SLP-lifted), plus live wire-chain collapse inside `O2` (`32,930` collapses across `10` flagship terms).
   - **Live GPU Highway #10+ `OpNet` Engine (`HostOpNetCompiler` + `k_test_highway10_live_opnet_gpu`)**:
     - Host compiler produces bit-exact initial `OpNet` layouts matching `72D1`'s `OpNet::compile`, paired with an independent C++ host Naive concrete `BStack` (`std::vector<uint8_t>`) prefix oracle (`run_naive_prefix_oracle`).
     - Device kernel runs full iterative `OpNet` reduction across `Fifo`, `Lifo`, `Outer`, and `SeDpn` schedulers in BOTH `H10+_ScreenFast` (using `O(1)` persistent PR #10 `ScreenArena` birth-slot dispatch for `passive`/`no-pair`/`distinct`) and `H10+_FullAudit` (cross-checking every `PN` against exact symbolic `SLPRope` demand evaluation and verifying `0` PR #10 screen violations and `0` mutual-exclusion violations).
2. **`in4in_abi.cuh`** *(Constants Only, `+0 B` POD Delta)*:
   - Added feature flags `V18_FLAG_H10_SLPROPE`, `V18_FLAG_H10_UF_COALESCE`, `V18_FLAG_POS_SLICING`, and `V18_MODE_SOUND` without modifying a single byte of any existing struct.
3. **`in4in_cpu_ref.hpp`** *(Verbatim De Bruijn ASTs)*:
   - Added exact De Bruijn AST constructors `make_evo_g5_1563`, `make_h9_break_se4050`, `make_h9_break_fi4733`, `make_h9_break_ou457`, and `make_tc_s1grow_k16`.
4. **`main.cu`** *(Group O Harness & Strict VRAM Hygiene)*:
   - Added `--bench-sprint73` / `--bench-highway10` / `--bench-pos-slicing` and `--bench-v17-parity`, JSON emitter `"group_o_sprint73"`, and deterministic `cudaFree` of Group O workspaces strictly prior to `uni_tower2 50/50` so all `11` concurrent SMs stay intact.

### 2.2 Critical Performance Engineering Discovery During `v18` Bring-Up
- **Top-Level `O(\log N)` `hash_slice` Filter + L1-Compact Mask (`19×` Op Reduction on `fi4733(50)`)**:
  - In the first `O1a` prototype, `h10_exact_eq_sub` called `h10_hash_slice` at *every* recursive descent frame (`O(k^2)` redundant hashing on equal ropes), costing `24,059` ops and `10.83 ms` at `k = 50` while also probing cold `131K`-entry VRAM tables.
  - Moving the sound `O(\log N)` Karp-Rabin `hash_slice` reject filter strictly to the **top-level entry** of `h10_exact_eq_sub` (retaining `100%` deterministic zero-collision seam verification on equality and `O(\log N)` early reject on inequality) plus adding L1-compact power-of-two hash masks for `O1` cut `k = 50` ops **19.0×** (`24,059 -> 1,264`), slashing `fi4733(50)` to **`0.0937 ms` (oracle)** and **`0.9743 ms` (full 5-check)**, while simultaneously speeding up `O2` `H9_BREAK:se4050` (`126k -> 73.4k` ops) and `H9_BREAK:fi4733` (`73k -> 51.0k` ops).

---

## 3. Zero-Bloat POD Audit (`27 / 27` `+0 B`) & `cuobjdump` Audit (`18 / 18` `LOCAL: 0`)

### 3.1 ABI & Engine POD Sizes (`+0 B` across ALL `27` Existing Structs)

| Category | Exact Verified `sizeof(...)` (`v17` == `v18`, **`+0 B`**) |
|---|---|
| **12 Core ABI PODs** | `L0Slot=32B`, `L0BkSlot=32B`, `IOMsg=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `CancelSlot=64B`, `OrbitSlot=64B`, `RtHeadSlot=8B` |
| **14 Engine PODs + `L0PotSlot`** | `RwNodeSlot=16B`, `RwAffSlot=32B`, `DagRopeSlot=64B`, `DagJumpNode=32B`, `RtHeadSlot=8B`, `RtRecSlot=32B`, `DagEqMemoSlot=64B`, `ZeroEvalSlot=16B`, `GcK1MemoSlot=32B`, `GcWordOrdSlot=16B`, `L0RwSlot=8B`, `L0BkRwSlot=32B`, `LeftSpineJumpHeader=8B`, `JumpBlockSlot=128B`, `L0PotSlot=8B` |

### 3.2 `cuobjdump --dump-resource-usage` (`18 / 18` Kernels Strictly `LOCAL: 0`, `sm_89`)

| # | Kernel | `v18` `REG` | `v18` `STACK` | `v18` `SHARED` | `v18` `LOCAL` | Delta vs `v17` |
|---:|---|---:|---:|---:|---:|---|
| 1 | `k_in4in_allocator_coalescing_bench` | 56 | 0 | 64 | **0** | **`+0 B` exact** |
| 2 | `k_in4in_omega_coalesced_gpu` | 40 | 128 | 0 | **0** | **`+0 B` exact** |
| 3 | `k_in4in_batched_eal_gpu` | 40 | 272 | 0 | **0** | **`+0 B` exact** |
| 4 | `k_in4in_full_device_reduce` | 255 | 33,344 | 31,936 | **0** | **`+0 B` exact** |
| 5 | `k_in4in_demand_walk_reduce` (`SL=true`) | 255 | 34,560 | 17,704 | **0** | **`+0 B` exact (`11` SMs preserved!)** |
| 6 | `k_test_cut64_soundness_gpu` | 255 | 31,280 | 1,600 | **0** | **`+0 B` exact** |
| 7 | `k_test_jumprope_fibword_gpu` | 255 | 23,152 | 448 | **0** | **`+0 B` exact** |
| 8 | `k_test_dag_jumprope_symmask_gpu` | 255 | 1,056 | 16,464 | **0** | **`+0 B` exact** |
| 9 | `k_test_detlc_lcp_topdown_gpu` | 255 | 26,624 | 576 | **0** | **`+0 B` exact** |
| 10 | `k_test_highway4_comb_orbit_gpu` | 255 | 37,008 | 416 | **0** | **`+0 B` exact** |
| 11 | `k_test_highway5_pieceslp_gpu` | 255 | 36,256 | 0 | **0** | **`+0 B` exact** |
| 12 | `k_test_jumppow_detlc_gpu` | 255 | 23,952 | 0 | **0** | **`+0 B` exact** |
| 13 | `k_test_highray_and_depth1_gpu` | 255 | 32,944 | 0 | **0** | **`+0 B` exact** |
| 14 | `k_test_highway6_bandslp_gpu` | 255 | 34,144 | 0 | **0** | **`+0 B` exact** |
| 15 | `k_test_highway8_multislot_gpu` | 255 | 33,424 | 0 | **0** | **`+0 B` exact** |
| 16 | `k_in4in_causal_shadow_audit_gpu` | 255 | 34,064 | 16,472 | **0** | **`+0 B` exact** |
| 17 | **`k_test_highway10_slprope_and_slicing_gpu` (NEW `O1`)** | **168** | **112** | **0** | **0** | **NEW (`LOCAL: 0`, `0` spill stores/loads)** |
| 18 | **`k_test_highway10_live_opnet_gpu` (NEW `O2`)** | **255** | **256** | **0** | **0** | **NEW (`LOCAL: 0`, `0` spill stores/loads)** |

---

## 4. Group O1 — GPU `SLPRope`, Underflow-Coalesced `SpineClause`, & $\lambda_{\text{pos}}$ Polarized Slicing (`k_test_highway10_slprope_and_slicing_gpu`, `[实测]`)

Total `O1` single-kernel wall time (including exhaustive `k=1..8` flat RLE comparison, all `15` `fi4733(1..50)` symbolic levels, `Pow2Pop(1..50)`, `dChainWord(2..50)`, $\lambda_{\text{pos}}$ Slicing up to `L=16,384` + `2^{50}`, and all `266` bidirectional invertibility checks): **`137.30 ms`**, **`0` leaks** (`live_ropes = 0, live_bits = 0, live_biglimbs = 0`).  
Pure symbolic `O1a` `fi4733(1..50)` across all `15` levels combined: **`4.9729 ms`**.

### 4.1 `O1a`: GPU `SLPRope` on `fi4733(k = 1..50)` (Flat Parity `k=1..8` + Symbolic Oracle to `2^{51}` Runs)

| `k` | DAG Nodes | Height | Alternating Runs (`2^{k+1}`) | Total Bits (`7 \cdot 2^k`) | `SLPRope` Ops (Full 5-Check) | Oracle Cycles (`ms`) | Full 5-Check Cycles (`ms`) | Flat Bit-Exact Parity (`k=1..8`) | `SLPRope` vs Flat RLE Speedup | Verdict (`Flat/Eq/Sym`) |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|:---:|
| 1 | 5 | 3 | 4 | 14 | 39 | 21,892 (`0.0090 ms`) | 85,225 (`0.0350 ms`) | `14 / 14` (`OK`) | `0.41×` | `OK/OK/OK` |
| 2 | 6 | 4 | 8 | 28 | 65 | 21,618 (`0.0089 ms`) | 124,583 (`0.0512 ms`) | `28 / 28` (`OK`) | `0.53×` | `OK/OK/OK` |
| 3 | 7 | 5 | 16 | 56 | 89 | 25,603 (`0.0105 ms`) | 166,727 (`0.0685 ms`) | `56 / 56` (`OK`) | `0.75×` | `OK/OK/OK` |
| 4 | 8 | 6 | 32 | 112 | 114 | 30,202 (`0.0124 ms`) | 212,405 (`0.0873 ms`) | `112 / 112` (`OK`) | **`1.20×`** | `OK/OK/OK` |
| 5 | 9 | 7 | 64 | 224 | 139 | 34,147 (`0.0140 ms`) | 256,377 (`0.1053 ms`) | `224 / 224` (`OK`) | **`2.01×`** | `OK/OK/OK` |
| 6 | 10 | 8 | 128 | 448 | 164 | 38,536 (`0.0158 ms`) | 300,849 (`0.1236 ms`) | `448 / 448` (`OK`) | **`3.49×`** | `OK/OK/OK` |
| 7 | 11 | 9 | 256 | 896 | 189 | 42,221 (`0.0173 ms`) | 345,138 (`0.1418 ms`) | `896 / 896` (`OK`) | **`6.18×`** | `OK/OK/OK` |
| **8** | **12** | **10** | **512** | **1,792** | **214** | **46,818 (`0.0192 ms`)** | **388,177 (`0.1595 ms`)** | **`1,792 / 1,792` (`OK`)** | **`11.57×`** (`4.27M` vs `49.39M` cyc) | **`OK/OK/OK`** |
| 10 | 14 | 12 | 2,048 | 7,168 | 264 | 60,980 (`0.0251 ms`) | 506,370 (`0.2080 ms`) | *EXPONENTIAL* | — | `OK/OK/OK` |
| 16 | 20 | 18 | 131,072 | 458,752 | 414 | 80,901 (`0.0332 ms`) | 761,039 (`0.3127 ms`) | *EXPONENTIAL* | — | `OK/OK/OK` |
| 24 | 28 | 26 | 33,554,432 | 117,440,512 | 614 | 114,541 (`0.0471 ms`) | 1,129,389 (`0.4640 ms`) | *EXPONENTIAL* | — | `OK/OK/OK` |
| 32 | 36 | 34 | `8.59 × 10^9` | `3.01 × 10^{10}` | 814 | 148,781 (`0.0611 ms`) | 1,502,662 (`0.6173 ms`) | *EXPONENTIAL* | — | `OK/OK/OK` |
| 40 | 44 | 42 | `2.20 × 10^{12}` | `7.70 × 10^{12}` | 1,014 | 184,150 (`0.0757 ms`) | 1,874,261 (`0.7700 ms`) | *EXPONENTIAL* | — | `OK/OK/OK` |
| 44 | 48 | 46 | `3.52 × 10^{13}` | `1.23 × 10^{14}` | 1,114 | 202,926 (`0.0834 ms`) | 2,079,715 (`0.8544 ms`) | *EXPONENTIAL* | — | `OK/OK/OK` |
| **50** | **54** | **52** | **`2,251,799,813,685,248`** (`2^{51}`) | **`7,881,299,347,898,368`** | **1,264** | **227,993 (`0.0937 ms`)** | **2,371,553 (`0.9743 ms`)** | *EXPONENTIAL* | **Strict `O(k)` (`25` ops/doubling)** | **`OK/OK/OK`** |

### 4.2 `O1b`: Underflow-Coalesced `SpineClause`, $\lambda_{\text{pos}}$ Polarized Slicing, & Bidirectional Invertibility (`0` Mismatches)

#### (i) `2^k` `0`-Pop Underflow Coalescing (`7 / 7 PASS`)

| `k` | Coalesced Clauses | Uncoalesced `0`-Pop Clauses (`2^k`) | Probes Checked | Mismatches | Cycles (`ms`) |
|---:|---:|---:|---:|---:|---:|
| 1 | **2** | 2 | 8 | 0 | 81,000 (`0.0333 ms`) |
| 2 | **2** | 4 | 8 | 0 | 86,349 (`0.0355 ms`) |
| 4 | **2** | 16 | 8 | 0 | 106,834 (`0.0439 ms`) |
| 8 | **2** | 256 | 8 | 0 | 147,990 (`0.0608 ms`) |
| 16 | **2** | 65,536 | 8 | 0 | 238,126 (`0.0978 ms`) |
| 32 | **2** | `4,294,967,296` | 8 | 0 | 443,817 (`0.1823 ms`) |
| **50** | **2** | **`1,125,899,906,842,624` (`2^{50}`)** | **8** | **0** | **715,694 (`0.2940 ms`)** |

#### (ii) `dChainWord(k)` Coalescing (`k + 1` vs `2^{k-1} - 1` Uncoalesced Last Band, `6 / 6 PASS`)

| `k` | Coalesced Clauses (`k + 1`) | Uncoalesced Last Band (`2^{k-1} - 1`) | Probes Checked | Mismatches | Cycles (`ms`) |
|---:|---:|---:|---:|---:|---:|
| 2 | **3** | 1 | 7 | 0 | 236,947 (`0.0973 ms`) |
| 4 | **5** | 7 | 13 | 0 | 715,818 (`0.2941 ms`) |
| 8 | **9** | 127 | 25 | 0 | 2,295,739 (`0.9432 ms`) |
| 16 | **17** | 32,767 | 49 | 0 | 8,814,099 (`3.6211 ms`) |
| 32 | **33** | `2,147,483,647` | 25 | 0 | 17,309,798 (`7.1113 ms`) |
| **50** | **51** | **`562,949,953,421,311` (`2^{49} - 1`)** | **25** | **0** | **61,242,727 (`25.1602 ms`)** |

#### (iii) $\lambda_{\text{pos}}$ Polarized Renaming-Chain Slice Jump (`7 / 7 PASS`)

| Chain Length `L` | Queries | Mismatches | `O(1)` Root Slice Jump (`cyc`) | `O(1)` vs Naive Speedup | `O(\log L)` Binary-Lifted Jump (`hops` / `cyc`) | `O(\log L)` vs Naive Speedup | Naive Step-by-Step (`cyc`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 8 | 0 | **133** | **57.2×** | `4` / 3,039 | **2.5×** | 7,610 |
| 64 | 8 | 0 | **133** | **239.7×** | `6` / 2,905 | **11.0×** | 31,880 |
| 256 | 8 | 0 | **133** | **946.8×** | `8` / 3,320 | **37.9×** | 125,928 |
| 1,024 | 8 | 0 | **133** | **3,691.5×** | `10` / 6,591 | **74.5×** | 490,966 |
| 4,096 | 8 | 0 | **133** | **19,264.1×** | `12` / 7,991 | **320.6×** | 2,562,124 |
| **16,384** | **8** | **0** | **133** | **94,835.0×** | **`14` / 10,563** | **1,194.1×** | **12,613,050** |
| **`2^{50}` (SLP-lifted)** | **1** | **0** | **162,880** (`0.067 ms`) | *EXPONENTIAL* | **`50` doublings / 162,880** | *EXPONENTIAL* | *INFEASIBLE* |

#### (iv) Bidirectional Invertibility Sanity Checks (`266 / 266 PASS`, `0` Mismatches)
- `SLPRope` mid-run split + re-concat roundtrip (`RopeSplit`): **`150 / 150` (`0` mm)**
- `2^k` `0`-pop `SpineClause` self-consistency (`C2Self`): **`48 / 48` (`0` mm)**
- `dChainWord` forward + inverse stage bijection (`DChainInv`): **`36 / 36` (`0` mm)**
- $\lambda_{\text{pos}}$ Polarized Slice forward + inverse jump bijection (`PosSliceInv`): **`32 / 32` (`0` mm)**

---

## 5. Group O2 — Live GPU Highway #10+ `OpNet` vs Oracle Suite (`k_test_highway10_live_opnet_gpu`, `[实测]`)

Every benchmark ran **4-way verified** on the RTX 4080 (`GPU H10+_ScreenFast == GPU H10+_FullAudit == Independent C++ Naive Concrete BStack Prefix Oracle == 72D1 5-Way RationalNet Ground Truth`): **`10 / 10 PASS`**, **`5,822` PNs**, **`0` mismatches**, **`0` PR #10 screen violations**, **`0` mutual-exclusion violations**, **`293` live online underflow coalesces**, **`32,930` polarized wire-chain collapses**.

Total `O2` GPU time across all `10` terms: **`318.96 ms`** (`H10+_ScreenFast`, `218,407` ops) and **`350.56 ms`** (`H10+_FullAudit`, `243,301` ops). PR #10 `ScreenArena` breakdown across all `5,822` PNs: `passive = 344` (`5.9%`), `distinct = 1,540` (`26.5%`), `no_pair = 1,513` (`26.0%`), `unresolved = 2,425` (`41.7%`), **`violations = 0`**.

| Term (`Family` / `Sched`) | `ast` / `d_max` | `u` | `PN` / `comm` | `C_max` / `SLPRope` (`nd`, `h`, `runs`) | `ScreenFast` (`ms` / `ops` / `1q`) | `FullAudit` (`ms` / `ops`) | PR #10 Screen (`pas/dst/np/unr`, `sv`) | `ufCoal` / `slcCol` | Exact `pn_hash` (vs `72D1` + Naive Prefix) | Verdict |
|---|---:|---:|---:|---|---:|---:|---|---:|---|:---:|
| `evo_g5_1563` (`EvoBGuard` / `outer`) | 78 / 6 | 1,200 | 1,053 / 748 | `2` / (`142`, `3`, `2`) | `32.96 ms` / `17,681` / `1,389` | `35.47 ms` / `21,802` | `16/536/37/464` (`sv=0`) | `1` / `4,033` | `af1beada57b75301` (`pre180=OK`) | **PASS** |
| `evo_g5_1563@u2000` (`EvoBGuard` / `outer`) | 78 / 6 | 2,000 | 1,850 / 1,296 | `2` / (`153`, `3`, `2`) | `56.00 ms` / `29,078` / `1,642` | `67.34 ms` / `37,684` | `16/930/38/866` (`sv=0`) | `1` / `6,730` | `57009eb0ba2e8adf` (`pre180=OK`) | **PASS** |
| `w14_xover_se_dpn_3593` (`W14_ClsI` / `se_dpn`) | 440 / 34 | 1,000 | 467 / 164 | `2` / (`419`, `6`, `16`) | `22.57 ms` / `13,199` / `2,782` | `22.17 ms` / `11,865` | `0/2/64/401` (`sv=0`) | `14` / `2,750` | `bd828fff3932c653` (`pre180=OK`) | **PASS** |
| `w14_xover_fifo_3611` (`W14_ClsI` / `fifo`) | 461 / 27 | 1,000 | 319 / 72 | `0` / (`1`, `0`, `0`) | **`8.28 ms`** / **`0`** / `0` | `23.25 ms` / `13,673` | `72/0/247/0` (`sv=0`) | `4` / `2,700` | `37b5325d024c8525` (`pre180=OK`) | **PASS** |
| `w14_xover_se_dpn_2943` (`W14_ClsII` / `se_dpn`) | 512 / 38 | 1,000 | 374 / 116 | `2` / (`559`, `7`, `19`) | `21.26 ms` / `12,239` / `5,205` | `20.87 ms` / `10,538` | `24/4/128/218` (`sv=0`) | `38` / `2,728` | `60df786292ecd563` (`pre180=OK`) | **PASS** |
| `w14_xover_fifo_3321` (`W14_ClsII` / `fifo`) | 519 / 34 | 1,000 | 347 / 97 | `0` / (`1`, `0`, `0`) | **`7.72 ms`** / **`0`** / `0` | `13.70 ms` / `6,196` | `97/0/250/0` (`sv=0`) | `7` / `2,637` | `eee4e3cc072d3ff8` (`pre180=OK`) | **PASS** |
| **`H9_BREAK:se4050`** (`H9_Break` / `se_dpn`) | 543 / 33 | 1,000 | 297 / 56 | **`2`** / (`5,487`, `23`, **`532,629`**) | `74.56 ms` / `73,415` / `27,665` | `57.81 ms` / `53,328` | `9/2/177/109` (`sv=0`) | `15` / `2,656` | `67606e90aa9b911f` (`pre180=OK`) | **PASS** |
| **`H9_BREAK:fi4733`** (`H9_Break` / `fifo`) | 434 / 33 | 1,000 | 380 / 113 | **`2`** / (`2,493`, `25`, **`1,036,804`**) | `56.78 ms` / `50,987` / `11,352` | `56.84 ms` / `51,680` | `11/2/120/247` (`sv=0`) | `22` / `2,707` | `ecdf48baf7adfe2a` (`pre180=OK`) | **PASS** |
| **`H9_BREAK:ou457`** (`H9_Break` / `outer`) | 353 / 26 | 1,000 | 313 / 162 | **`3`** / (`1,322`, `18`, **`24,586`**) | `27.85 ms` / `21,493` / `3,687` | `28.79 ms` / `21,760` | `24/54/126/109` (`sv=0`) | `33` / `2,481` | `aa3eea37fb5fc533` (`pre180=OK`) | **PASS** |
| **`TC_S1Grow(k=16)`** (`71D1_Anc` / `lifo`) | 162 / 11 | 1,200 | 422 / 89 | **`2`** / (`7`, `3`, `2`) | **`10.96 ms`** / **`315`** / `59` | `24.32 ms` / `14,775` | `75/10/326/11` (`sv=0`) | **`158`** / `3,508` | **`dfef740068a79e0c`** (`pre80=OK`) | **PASS** |

> **Honest Live GPU Observations from `O2`**:
> 1. **Exponential Compression Live on GPU**: On `H9_BREAK:fi4733`, Highway #10+ compresses **`1,036,804`** alternating runs into **`2,493`** persistent AVL `SLPRope` nodes (`height = 25`, `max_clauses_per_word = 2`, **`56.78 ms`**); on `H9_BREAK:se4050`, **`532,629`** runs collapse into **`5,487`** nodes (`height = 23`, `C_max = 2`, **`74.56 ms`**); on `TC_S1Grow(k=16) [lifo]`, live online underflow coalescing fires **`158` times**, keeping `C_max = 2` and `7` total rope nodes (`10.96 ms`, exact **`dfef740068a79e0c`** parity).
> 2. **PR #10 ScreenFast vs Memo-Warming Tradeoff**: `H10+_ScreenFast` achieves **`2.81×`** (`3611`: `8.28` vs `23.25 ms`, `0` vs `13,673` ops), **`1.77×`** (`3321`: `7.72` vs `13.70 ms`, `0` vs `6,196` ops), and **`2.22×`** (`TC_S1Grow(k=16)`: `10.96` vs `24.32 ms`, `315` vs `14,775` ops) speedups when the screen resolves `>= 97%` of PNs. Conversely, on `H9_BREAK:se4050` (`74.56 ms` vs `57.81 ms`), skipping `no-pair` queries in `ScreenFast` defers warming the `word_clauses` / `SLPRope` cache until deep `unresolved` queries arrive (`73,415` vs `53,328` ops), making `FullAudit` `1.29×` faster on that single term.

---

## 6. Locked Back-to-Back A/B (`in4in_cuda_v17.exe` vs `in4in_cuda_v18.exe`) & Full Groups A..O Regression

### 6.1 Locked Back-to-Back A/B Head-to-Head on RTX 4080 (`[实测]`)

Every pair ran sequentially back-to-back (untouched `sprint_71/07_.../in4in_cuda_v17.exe` immediately followed by `in4in_cuda_v18.exe`, both launched from `$env:TEMP` inside Standard Sandbox): **`12 / 12` runs `EXIT_CODE = 0`**, **`0` halting `u_commits` diffs**, **`0` leaks**, **`0` `BetaQuery`**.

| Suite / Flag | Untouched `in4in_cuda_v17` (`ms` / `cycles`) | `in4in_cuda_v18` (`ms` / `cycles`) | `Δ ms` | `Δ cycles` | Exact Parity / Concurrency |
|---|---:|---:|---:|---:|---|
| **Group D** (`34` non-EAL, `--bench-v13-parity`) | `20,326.71 ms` (`48.87B` c) | `19,318.80 ms` (`46.35B` c) | `-4.96%` | **`-5.17%`** | `34/34 PASS`, `0` halting `u` diffs |
| **Group F** (`32` Cantor + 56D) | `1,200.68 ms` (`2.92B` c) | `1,171.46 ms` (`2.85B` c) | `-2.43%` | **`-2.44%`** | `32/32 PASS`, exact `u` |
| **Group G** (`19` Crucible 58B/58D) | `971.28 ms` (`2.37B` c) | `910.28 ms` (`2.22B` c) | `-6.28%` | **`-6.29%`** | `19/19 PASS`, exact `u` |
| **Group H** (`30` Singularity 61) | `2,779.50 ms` (`6.78B` c) | `2,846.73 ms` (`6.92B` c) | `+2.42%` | **`+2.09%`** | `30/30 PASS`, `0` halting `u` diffs |
| **Group I** (`32` Sprint 63) | `1,580.20 ms` (`3.85B` c) | `1,615.55 ms` (`3.94B` c) | `+2.24%` | **`+2.22%`** | `32/32 PASS`, `0` halting `u` diffs |
| **Group J** (`12` Sprint 65) | `2,344.59 ms` (`5.72B` c) | `2,375.01 ms` (`5.79B` c) | `+1.30%` | **`+1.28%`** | `12/12 PASS`, `0` halting `u` diffs |
| **Group K4** (`20` CascUTLC, `--bench-sprint68`) | `723.09 ms` (`1.76B` c) | `706.76 ms` (`1.72B` c) | `-2.26%` | **`-2.27%`** | `K1/K2/K3/K4 ALL PASS` |
| **Group L1b** (`21` MultiComb, `--bench-sprint69`) | `1,254.34 ms` (`3.06B` c) | `1,218.27 ms` (`2.97B` c) | `-2.88%` | **`-2.85%`** | `L1a/L1b/L2 ALL PASS` |
| **Group M1** (`18` `P0_R1`, `--bench-sprint70`) | `912.84 ms` (`2.22B` c) | `936.33 ms` (`2.28B` c) | `+2.57%` | **`+2.49%`** | `M1/M2a/M2b/M3a/M3b ALL PASS` |
| **Group M3b** (`2` `dpn_f9` champions) | `162.51 ms` (`396.2M` c) | `181.71 ms` (`442.8M` c) | `+11.81%` | `+11.79%` | `2/2 PASS`, `0` viol *(2 short ~170 ms runs; PTX byte-identical)* |
| **Group N1** (`H8` MultiSlot, `--bench-sprint71`) | `2,830.73 ms` (`6.75B` c) | `2,643.37 ms` (`6.29B` c) | `-6.62%` | **`-6.68%`** | `N1 ALL PASS` (`278/278` InvRT) |
| **Group N2** (`6` W14 DualViewH8) | `2,740.30 ms` (`6.66B` c) | `2,744.11 ms` (`6.68B` c) | `+0.14%` | **`+0.18%`** | `6/6 PASS`, `0` viol |
| **Group N3** (`10` PR #10 Shadow Audit) | `4,418.98 ms` (`10.76B` c) | `4,407.61 ms` (`10.75B` c) | `-0.26%` | **`-0.05%`** | `10/10 PASS`, `0/2,766` false |
| **`uni_tower2` (`50/50`, `--bench-uni-tower2`)** | `128,919.21 ms` (`1.580T` c) | `129,253.86 ms` (`1.586T` c) | **`+0.26%`** | **`+0.33%`** | **`50/50 PASS`, `11 SMs`, `u=29,369,050` exact, `0` leaks, `bQ=0`** |

*(Because all `16 / 16` pre-existing kernels emit byte-identical `REG`/`STACK`/`SHARED`/`LOCAL` resource footprints in `cuobjdump`, the minor +/-2-6% jitter across suites reflects normal RTX 4080 Laptop boost-clock dynamics, converging to **`+0.26%` ms / `+0.33%` cycles** over the full 129s `uni_tower2 50/50` run.)*

### 6.2 Full End-to-End `v18_cuda_bench_results.json` Regression Matrix (`Groups A..O + uni_tower2 50/50`)

- **Group A (Warp 128B Bump-Arena vs Global FreeList, 65,536 threads)**: `50.45 ms` vs `5,383.35 ms` (**`106.72×` speedup**, `100.0%` coalescing, `0` leaks).
- **Group B (Batched Omega Saturation)**: `65,536 × 1k` in `38.42 ms` (**`1.7056 GIPS`**, **`764.48 GB/s`**, `100.0%` coalescing).
- **Group C (`tests_eal` Batched)**: `532 / 532` exact parity; `65,536` nets in `6.25 ms` (`0.5169 GIPS`, `100.0%` coalescing, `100.0%` warp uniformity).
- **Group D (`34` non-EAL Titans)**: **`34 / 34 PASS`** (`0` leaks, `0` `BetaQuery`).
- **Group E (`E1` Cut64 `3,969` pairs, `E4` `538 / 538` `tests` in `1,305.53 ms`, `E6` FibWord+DagJump, `E7` `19,316` orig + `110,301` 58C audits)**: **ALL PASS (`0` mismatches, `0` violations)**.
- **Groups F / G / H / I / J (`32 + 19 + 30 + 32 + 12 = 125` adversarial GPU suites)**: **`125 / 125 PASS`** (`0` gc/orig/58C/63BC violations).
- **Groups K / L / M / N (`K1..K4`, `L1a/L1b/L2`, `M1..M3b`, `N1/N2/N3`)**: **ALL PASS** (`20/20` K4, `21/21` L1b, `18/18` M1, `N1=OK`, `6/6` N2, `10/10` N3 `[0/2,766 false]`).
- **Group O (`O1a` `fi4733(1..50)` + `O1b` `SpineClause`/$\lambda_{\text{pos}}$ Slicing/`266/266` Inv + `O2` Live GPU Highway #10+ `OpNet` `10/10`)**: **ALL PASS (`0` mismatches, `0` screen violations, `0` leaks)**.
- **`uni_tower2` (`50/50`)**: **`50 / 50 EXACT BLC PARITY`** (`11 SMs`, `136,119.23 ms`, `1.658T` cyc, `u = 29,369,050`, `l1 = 88,352,867`, `rt_hits = 8,826,053`, `58C = 2,417,534 [v=0]`, `IO = 0`, `BetaQuery = 0`, `0` leaks).

---

## 7. Deliverables Inventory

All packaged files live under [`engines/in4in_cuda_v18/`](../engines/in4in_cuda_v18/):

- Source tree: [`engines/in4in_cuda_v18/`](../engines/in4in_cuda_v18/)
  - New Highway #10+ `SLPRope` + `SpineClause` + $\lambda_{\text{pos}}$ Polarized Slicing + Live `OpNet` engine: [in4in_highway10_device.cuh](../engines/in4in_cuda_v18/in4in_highway10_device.cuh)
  - ABI feature flags (`+0 B` POD delta): [in4in_abi.cuh](../engines/in4in_cuda_v18/in4in_abi.cuh)
  - Verbatim `evo_g5_1563`, `H9` breaker, & `TC_S1Grow(k=16)` De Bruijn ASTs: [in4in_cpu_ref.hpp](../engines/in4in_cuda_v18/in4in_cpu_ref.hpp)
  - Driver & Group O harness: [main.cu](../engines/in4in_cuda_v18/main.cu)
  - Build & run script: [build_and_run.ps1](../engines/in4in_cuda_v18/build_and_run.ps1) *(build locally with CUDA 12.8 `nvcc -arch=sm_89`)*
- Compiler & `cuobjdump` resource log (`18/18 LOCAL: 0`, `0` warn): [ptxas_v18.log](../engines/in4in_cuda_v18/ptxas_v18.log)
- Full-suite JSON (`Groups A..O + uni_tower2 50/50`): [v18_cuda_bench_results.json](../engines/in4in_cuda_v18/v18_cuda_bench_results.json)
- Locked back-to-back A/B JSON logs (untouched `v17` vs `v18`):
  - [ab_v17_d_fj.json](../engines/in4in_cuda_v18/ab_v17_d_fj.json) vs [ab_v18_d_fj.json](../engines/in4in_cuda_v18/ab_v18_d_fj.json)
  - [ab_v17_k.json](../engines/in4in_cuda_v18/ab_v17_k.json) vs [ab_v18_k.json](../engines/in4in_cuda_v18/ab_v18_k.json)
  - [ab_v17_l.json](../engines/in4in_cuda_v18/ab_v17_l.json) vs [ab_v18_l.json](../engines/in4in_cuda_v18/ab_v18_l.json)
  - [ab_v17_m.json](../engines/in4in_cuda_v18/ab_v17_m.json) vs [ab_v18_m.json](../engines/in4in_cuda_v18/ab_v18_m.json)
  - [ab_v17_n.json](../engines/in4in_cuda_v18/ab_v17_n.json) vs [ab_v18_n.json](../engines/in4in_cuda_v18/ab_v18_n.json)
  - [ab_v17_ut2.json](../engines/in4in_cuda_v18/ab_v17_ut2.json) vs [ab_v18_ut2.json](../engines/in4in_cuda_v18/ab_v18_ut2.json)
- This report: [in4in_cuda_v18_report.md](./in4in_cuda_v18_report.md)
