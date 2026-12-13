# Sprint 27 Track 27H Report — `IN4IN-HW` (`in4in_gpu_slab_rs` `v0.1.0`): GPU/ASIC-Friendly Flat-Slab S8S-IO / CTL-IO Engine

**Date**: 2026-12-13  
**Project Codename**: `Candidate 101` (`s8s10-cdd101`) — Track 27H  
**Engine Crate**: [in4in_gpu_slab_rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/Cargo.toml) (`v0.1.0`, `#![forbid(unsafe_code)]`, **0 external crates**, **0 compiler warnings**)  
**Structured Telemetry**: [results.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/results.json)  
**Read-Only Reference Baselines**: `in4in_fused_rs_v02` (`sprint_26/01_in4in_v02_deque_biglen`), `S8S_draft_v0.12.0_zh_cn.md` (S8S Ready/Publication & IO/CTL-IO), `LC_IC_system_design_draft_zh_cn.md` (§8.4 fixed 4-word LC-IC node layout, §9 `ARY`, §10 `CHAN/IO`).

---

## 1. Executive Summary `[实测]` / `[已证]`

Directly executing the hardware/GPU co-design goal for **IN4IN**, Track 27H designed and implemented **`in4in_gpu_slab_rs` (`IN4IN-HW` `v0.1.0`)**: a **100% Safe (`#![forbid(unsafe_code)]`), zero-dependency, zero-heap-per-node, flat `u32`-indexed slab interaction-net engine** combining LC-IC's fixed-width flat-memory node architecture with S8S's non-blocking `CTL_IO` / `IO_PAIR` / `IO_BETA` actor-channel discipline — while retaining **exact Pure-$F^+$ bookkeeping**, `ZerosNode`, `RepMod`, symmetric carry deques, interior shortcuts, and `> 10^{186}`-bit `BigLimbSlot` precision.

Key measured breakthroughs (`[实测]` from [results.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/results.json) & `cargo test --release -- --test-threads=1`):

1. **Complete Elimination of Heap/Lock Runtime Primitives on the Hot Path `[已证]`**:
   - **ZERO** `Arc`, **ZERO** `Box`, **ZERO** per-node `Vec`, **ZERO** `Mutex`, **ZERO** `RwLock`, **ZERO** `Condvar`, **ZERO** `HashMap` across the entire reduction hot path ([slab.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/slab.rs), [bigint.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/bigint.rs), [bits.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/bits.rs), [layer1.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/layer1.rs), [layer0.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/layer0.rs)).
   - **`zero_heap_alloc_during_run == true`** verified across **100%** of all 732 suite cases (`532` `tests_eal` + `200` `tests_sub200`) and all 26 benchmark runs: zero slab/ring capacity growth after initialization.
   - **`leak_free == true`** (`live == 0` across all 7 flat slabs: `L0Slot`, `L0BkSlot`, `L1RopeSlot`, `L1BitSlot`, `BigLimbSlot`, `BasePtSlot`, `ZEntrySlot`, plus `allocated == reclaimed`) and **`cert_violations == 0`** (online BipolarAF `(4, 6, 21)` potential certificate) on **100%** of runs.
2. **Massive Wall-Clock Speedups Over Heap-Based `in4in_fused_rs_v02` `[实测]`**:
   - **`Comm4_Sq(3)`** (`u = 98,337`, `158b` / `48 digits` = `$2.87 \times 10^{47}$` bits, natively exercising `55,283` peak `BigLimbSlot` chains): **`2,255.05 ms` (1T) -> `1,039.60 ms` (4T, `2.17×` speedup)** — **`2.0×` faster than `in4in_fused_rs_v02` cold (`2,028 ms`)**, **`9.0×` faster than `in4in_v02` bench-all (`9,304 ms`)**, and **`2.4×` faster than monolithic `ls10_bk_rs_v36` (`2,528 ms`)**!
   - **`SqAltF0F1(5)`** (`u = 17,959`, `72b` / `22 digits` = `$2.76 \times 10^{21}$` bits): **`267.21 ms` (1T) -> `140.55 ms` (4T, `1.90×` speedup)** — **`9.0×–9.2×` faster** than `in4in_fused_rs_v02` (`2,414 ms` -> `1,290 ms`)!
   - **`Omega(100k)`** (`100,000` commits): **`70.36 ms`** (**`1.42M` commits/sec**, **`3.26×` faster** than `in4in_v02`'s `229.6 ms`) with **strict $O(1)$ peak slab slots: `peak_l0 = 12`, `peak_l0_bk = 4`, `peak_ropes = 16`, `peak_bits = 1`, `peak_zentries = 2`, `live = 0`**!
   - **`RC2^40`** (`2^{40}` Orbit-Jump): **`1.74 ms`** (**`9.6×` faster** than `in4in_v02`'s `16.7 ms`).
   - **`FC6_4step` / `FC10_4step`** (`RepMod` + `CTL_TRANS`): **`1.96 ms`** / **`3.22 ms`** (**`3.2×–4.2×` faster** than `in4in_v02`'s `6.22 ms` / `13.55 ms`).
   - **`DeadFan(4, 16, 64)`** (`PolClass::Mix` Lazy Layer-0): **`4.45 ms` / `5.44 ms` / `9.89 ms`** (**`3.5×` faster** than `in4in_v02` at `k = 64`), with `L1/u` collapsing from `160.32 -> 89.98 -> 48.47` and `70.7%–72.3%` L0-only no-IO hit rate.
   - **`tests_eal` (`532 / 532` exact alpha-eq)**: **`954.64 ms` (1T) -> `299.68 ms` (4T, `3.19×` speedup)**, **`48.73%`** pure EAL fast-path hit rate (`bk_handle == 0`), `0` leaks, `0` heap growths.
   - **`tests_sub200` (`200 / 200` exact alpha-eq, `200/200` halted)**: **`85.22 ms` (4T)**, **`38.21%`** pure EAL hit rate, `0` leaks.
3. **Wavefront/Warp Coalescing & `> 10^{186}`-Bit Precision `[实测]`**:
   - On `Comm4_Sq(3)`, `Warp(32)` achieves **`41.0%` mean warp occupancy (`13.12` active lanes/wavefront, peak `32/32`)**, compressing `194,606` sequential steps into **`14,832` disjoint wavefronts (`13.1×` fewer barriers)**; `Warp(64)` reaches **`16.16` lanes/wavefront (peak `64/64`, `16.2×` compression)**.
   - Direct `BigLimbSlot` verification ([verification.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/tests/verification.rs#L294-L351)) confirms exact `ZerosNode(2^620 + 137)` (`187` decimal digits `> 10^{186}` bits) and `2^{618}`-repeat `Rep`/`RepMod`/`Transport` queries with `live_bits == 0` and `live_big_limbs == 0`.

---

## 2. S8S Original IO / CTL-IO & LC-IC Hardware-First Architecture `[已证]`

### 2.1 Inspiration from S8S Ready/Publication (`CTL_IO`) & LC-IC Fixed-Word Layout

| Origin Concept | Reference Spec | Concrete `IN4IN-HW` Realization |
|---|---|---|
| **Fixed-Width Flat Node Memory** | `LC_IC_system_design_draft_zh_cn.md` §8.4 (`Tag, Addr0, Addr1, Special`) & §9 (`ARY`) | **`L0Slot` (`#[repr(C)]`, 32B = `8 × u32`)** with packed `u32` endpoints (`(nid+1)<<3 \| slot`) and `bk_handle: u32` (`0` for pure EAL!). Fits **2 nodes / 64B CPU cache line** and **4 nodes / 128B GPU warp transaction**. |
| **Non-Blocking Channel / Actor Dispatch** | `S8S_draft_v0.12.0_zh_cn.md` (`r.req.apply/split/force/normal`) & LC-IC §10 (`CHAN/IO`) | **`IOMsg` (`#[repr(C)]`, 32B POD)** carrying `IO_OP_PAIR_REQ`, `IO_OP_BETA_REQ`, `IO_OP_ACK_TRUE/FALSE` across two lock-free **Vyukov MPMC flat ring buffers** (`req_ring`, `ack_ring`). Layer-0 warps spawn `WaitBeta`/`WaitPair` handles and keep firing disjoint redexes while Layer-1 warps evaluate `Pure-F^+` queries asynchronously. |
| **S8S Ready/Publication (`RCON`/`RSSY`/`OPR0`/`OPR1`)** | `S8S_draft_v0.12.0_zh_cn.md` publication contract | Every `L1RopeSlot` & `L1BitSlot` is initialized privately, published via **`rc.store(1, Ordering::Release)`**, and exposed to concurrent warps via lock-free **`CTL_MEMO` CAS** (`Acquire`/`AcqRel`). Write-once **`shortcut_idx`** and **`base_pt_idx`** (`0 = unset, 1 = computing, idx+2 = ready`) implement lock-free spin-coalescing publication with zero `Mutex`/`Condvar`. |
| **Explicit Era Reclamation (`CTL_ERA`)** | S8S explicit `ERA` agent + IN4IN iterative reclamation | **`FlatEraRing`** (fixed-capacity preallocated `Vec<u64>` packing `(tag<<32) \| u32_idx`) decrements `AtomicU32 rc` (`fetch_sub(1, AcqRel)`), clears `CTL_MEMO` in $O(1)$ via stored `memo_bucket`, and pushes freed indices onto ABA-tagged **Treiber lock-free free-lists** (`AtomicU64 = (tag<<32) \| head_idx`). Zero OS `malloc`/`free` during reduction. |

### 2.2 Compile-Time Verified Fixed-Width POD Slab Layout `[已证]`

All struct sizes are enforced at compile time in [lib.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/lib.rs#L17-L28) and verified at runtime by `test_hardware_struct_sizes`:

| Slab / Packet Struct | Exact Size `[已证]` | Cache / Warp Fit | Layout & Role |
|---|---:|---|---|
| **`L0Slot`** | **32 B** | 2 / 64B line, **4 / 128B warp** | `tag_flags: u32`, `ports: [u32; 3]`, `bk_handle: u32` (`0` = EAL fast-path!), `aux: u32`, `aux2: u32`, `meta: u32`. |
| **`L0BkSlot`** | **32 B** | 2 / 64B line | Companion sidecar `[u32; 8]` allocated **only** when a Layer-0 node carries non-`Id` accumulators or is a `WaitBeta`/`WaitPair` continuation. |
| **`L1RopeSlot`** | **64 B** | **1 / 64B cache line** | `kind_depth`, `left_idx`, `right_idx`, `m_or_d`, `k_or_exp_lo`, `exp_hi_or_unf`, `lo`, `ts`, `sh`, `rc: AtomicU32`, `shortcut_idx: AtomicU32`, `base_pt_idx: AtomicU32`, `memo_head: AtomicU32`, `memo_bucket: AtomicU32`, `hash: AtomicU64`. |
| **`L1BitSlot`** | **64 B** | **1 / 64B cache line** | Hot SoA half: `kind_flags` (kind, `buf_len`, flags, height), `rc`, `left_idx`, `right_idx`, inline `u128` (`len_lo`, `len_hi` or `BigLimbSlot` idx), `h1`, `h2`, `head64`, `val_or_cnt`. |
| **`L1BitAuxSlot`** | **64 B** | **1 / 64B cache line** | Cold companion SoA half at the same `u32` index: `p1`, `p2`, `lz`, `lo`, `tz`, `to`, `big_mask`, `memo_bucket`, monotonic 64-bit `uid` (eliminates ABA in `CTL_TRANS` & `CTL_DROP` without holding strong RCs!). |
| **`BigLimbSlot`** | **64 B** | **1 / 64B cache line** | `rc: AtomicU32`, `next_idx: AtomicU32`, `limbs: [AtomicU64; 6]` (`384` bits/slot, chained for `> 128b` lengths up to `> 10^{186}`+ bits; stack arithmetic uses `Copy` 1024-bit `FlatLen`). |
| **`ZEntrySlot`** | **32 B** | 2 / 64B line | Lock-free Treiber CAS-prepend memo entry: `next_idx`, `s_in_rev`, `s_out`, `full_pop_bit`, `push_bit`, `pop_len_u32`, `pop_head64` (1-cycle 64-bit prefix filter!). |
| **`BasePtSlot`** | **8 B** | 8 / 64B line | Coalesced base-point cache `(s_out: AtomicI32, bit_idx: AtomicU32)`. |
| **`IOMsg`** | **32 B** | **4 / 128B warp** | S8S-IO request/ack packet: `op_flags`, `wait_slot`, `arg0_rope`, `arg1_rope`, `epoch_seq`, `src_lane`, `aux0`, `aux1`. |

### 2.3 Lock-Free S8S `CTL_*` Subsystems `[已证]`

- **`CTL_MEMO` (`CtlMemoTable`, [slab.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/slab.rs#L245-L417))**: Flat power-of-two `Vec<AtomicU64>` packing `(32b_hash_fp << 32) | u32_slot_idx`. On probe match, `try_retain` atomically CAS-increments `rc` (`cur >= 1 -> cur + 1`) **before** re-verifying the structural key, guaranteeing 100% ABA-free, lock-free deduplication across concurrent Layer-1 workers.
- **`CTL_TRANS` (`CtlTransTable`, [slab.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/slab.rs#L459-L580))**: Flat 2-way associative seqlock-verified table caching proven `Transport(L, X, Y, R)` overlaps (up to 768-bit offsets) keyed by monotonic 64-bit `L1BitAuxSlot.uid`s — zero RC cycles, zero locks.
- **`CTL_DROP` (`CtlDropCache`, [slab.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/src/slab.rs#L600-L690))**: Lock-free seqlock-verified cache for persistent deque `HeadBuf` refills (`drop_small_with_refill`), verified via `(dst_idx, dst_uid)` + `try_retain`.
- **`CTL_ERA` (`FlatEraRing`) + Treiber Free-Lists**: Every dead slot is reclaimed iteratively in `O(1)` amortized work with zero recursion and zero OS allocator calls.
- **Zero-`Arc` Multi-Core Split Ownership**: `IN4INHwMachine` splits into `shared: L1SharedHost` (`Sync`, holding `L1SlabStore` + `req_ring` + `ack_ring`) and `l0: L0CoreState`, allowing `std::thread::scope` OS workers (with safe 16 MiB stacks) to share `&self.shared` while Thread 0 executes Layer-0 wavefronts on `&mut self.l0` with zero `Arc`/`Mutex`/`Condvar`.

---

## 3. Verification & Soundness Audit `[实测]`

Command: `cargo test --release -- --test-threads=1` in [in4in_gpu_slab_rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/in4in_gpu_slab_rs/Cargo.toml)  
Result: **`7 / 7 PASSED` in `5.15 s`** (`0` compiler warnings, `0 unsafe`, `0` external crates, `0` leaks, `0` heap growth, `0` potential certificate violations):

1. `test_hardware_struct_sizes` — verifies exact hardware byte widths (`L0Slot=32B`, `L0BkSlot=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`, `ZEntrySlot=32B`, `BasePtSlot=8B`, `IOMsg=32B`).
2. `test_confluence_across_seq_warp32_warp64_and_4t` — exact bit-for-bit BLC normal-form confluence across **`Sequential`**, **`Warp(32)`**, **`Warp(64)`**, and **`MultiCoreWarp(4T, W=32)`** on `Dist_3`, `BTree_3`, `SqAltF0F1(2)`, `Comm4_Sq(1)`, `FC4_4step`, and `DeadFan(4)`.
3. `test_tests_eal_532_exact_zero_leaks` — **532 / 532** `tests_eal` exact alpha-eq readback under `Warp(32)`, `0` leaks, `0` heap growths, `0` cert violations.
4. `test_sq_alt_f0f1_1_to_5_and_biglen_182_digits` — `SqAltF0F1(1..5)` halting cleanly under `MultiCoreWarp(4T, W=32)` (`22` decimal digits = `72b` on `d = 5`), `0` leaks, `0` heap growths.
5. `test_comm4_sq_1_to_3_and_fc6_4step` — `Comm4_Sq(1..3)` (reaching `48` digits / `158b` on `d = 3`) and `FC6_4step` halting cleanly with `0` leaks and `0` heap growths.
6. `test_deadfan_rc2_40_and_omega_100k_o1_memory` — `DeadFan(4, 16, 64)` exact readback (`0000011100001110000111010`), `RC2^40`, and `Omega(100k)` verifying strict $O(1)$ peak slab slots (`peak_l0 = 12`, `peak_ropes = 16`, `peak_bits = 1`, `live = 0`).
7. `test_biglen_gt_186_digits_biglimb_slab_and_repmod` — direct `BitCtx` construction & verification of `ZerosNode(2^620 + 137)` (**`187` decimal digits `> 10^{186}` bits**) and `2^{618}`-repeat `Rep`/`RepMod`/`Transport` queries (positive & shifted negative checks) via `BigLimbSlot` chains with **`live_bits == 0` and `live_big_limbs == 0`**.

---

## 4. Measured Benchmarks & GPU/ASIC Hardware Telemetry `[实测]`

All measurements below are taken verbatim from [results.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/08_in4in_gpu_slab_ctl_io/results.json) (same-session release build, zero heap growth, zero leaks, zero cert violations on every row).

### 4.1 Exactness Suites (`tests_eal` 532 cases & `tests_sub200` 200 cases) `[实测]`

| Suite | Threads | Passed / Total | Halted | Mismatches | Leaks / Heap Growths | Pure EAL Hit Rate | Total `u` | Wall Time | 1T→4T Speedup |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|
| **`tests_eal`** | `1T` | **`532 / 532`** | `532` | `0` | `0 / 0` | **`48.73%`** | `27,149` | `954.64 ms` | — |
| **`tests_eal`** | `4T` | **`532 / 532`** | `532` | `0` | `0 / 0` | **`48.73%`** | `27,149` | **`299.68 ms`** | **`3.19×`** |
| **`tests_sub200`** | `4T` | **`200 / 200`** | `200` | `0` | `0 / 0` | **`38.21%`** | `11,731` | **`85.22 ms`** | — |

### 4.2 Mechanism B Titans: `SqAltF0F1(1..5)` & `Comm4_Sq(1..3)` (1T vs 4T, Warp-32 vs Warp-64 vs Seq) `[实测]`

| Benchmark | Mode | `u` | `L1/u` | Wall Time | 1T→4T | Wavefronts | Mean Lanes / WF (`Occ`) | Peak Lanes | No-IO L0% | Bytes / `u` | Max BitLen | Peak `L0 / Rope / Bit / BigL` | Leak0 / ZeroAlloc |
|---|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---|---|
| `SqAltF0F1(1)` | `warp32_1t` | `143` | `117.23` | `0.73 ms` | — | `209` | `1.43` (`4.5%`) | `7` | `74.2%` | `2,306 B` | `7b (2d)` | `72 / 305 / 100 / 0` | `true / true` |
| `SqAltF0F1(2)` | `warp32_1t` | `445` | `155.00` | `2.02 ms` | — | `675` | `1.30` (`4.1%`) | `9` | `73.9%` | `2,527 B` | `12b (4d)` | `163 / 923 / 620 / 0` | `true / true` |
| `SqAltF0F1(3)` | `warp32_1t` | `1,419` | `197.45` | `7.79 ms` | — | `2,173` | `1.28` (`4.0%`) | `11` | `74.1%` | `2,744 B` | `22b (7d)` | `540 / 2.8K / 2.3K / 0` | `true / true` |
| `SqAltF0F1(3)` | `warp32_4t` | `1,419` | `217.75` | `7.19 ms` | `1.08×` | `495` | `5.63` (`17.6%`) | `18` | `74.1%` | `2,782 B` | `22b (7d)` | `463 / 2.8K / 2.7K / 0` | `true / true` |
| `SqAltF0F1(4)` | `warp32_1t` | `4,889` | `291.98` | `43.33 ms` | — | `7,445` | `1.30` (`4.1%`) | `15` | `74.4%` | `3,118 B` | `39b (12d)` | `1.9K / 13.1K / 8.8K / 0` | `true / true` |
| `SqAltF0F1(4)` | `warp32_4t` | `4,889` | `304.15` | **`23.79 ms`** | **`1.82×`** | `1,315` | `7.34` (`23.0%`) | **`32`** | `74.4%` | `3,100 B` | `39b (12d)` | `1.7K / 13.4K / 9.1K / 0` | `true / true` |
| `SqAltF0F1(5)` | `seq_1t` | `17,959` | `485.86` | `268.09 ms` | — | `35,666` | `1.00` (`100%`) | `1` | `74.7%` | `3,718 B` | `72b (22d)` | `6.0K / 78.3K / 37.7K / 516` | `true / true` |
| `SqAltF0F1(5)` | `warp32_1t` | `17,959` | `485.87` | `267.21 ms` | — | `14,722` | `2.42` (`7.6%`) | **`32`** | `74.7%` | `3,719 B` | `72b (22d)` | `5.8K / 78.3K / 37.7K / 516` | `true / true` |
| `SqAltF0F1(5)` | `warp64_1t` | `17,959` | `485.86` | `264.52 ms` | — | `14,300` | `2.49` (`3.9%`) | **`62`** | `74.7%` | `3,718 B` | `72b (22d)` | `5.6K / 78.3K / 37.7K / 516` | `true / true` |
| **`SqAltF0F1(5)`** | **`warp32_4t`** | **`17,959`** | `500.17` | **`140.55 ms`** | **`1.90×`** | **`4,473`** | **`7.97` (`24.9%`)** | **`32`** | `74.7%` | `3,710 B` | `72b (22d)` | `6.6K / 78.9K / 38.0K / 516` | **`true / true`** |
| `Comm4_Sq(1)` | `warp32_1t` | `561` | `145.70` | `2.50 ms` | — | `779` | `1.42` (`4.4%`) | `12` | `74.5%` | `2,579 B` | `14b (4d)` | `196 / 1.1K / 860 / 0` | `true / true` |
| `Comm4_Sq(2)` | `warp32_1t` | `6,735` | `262.56` | `51.74 ms` | — | `8,393` | `1.57` (`4.9%`) | `22` | `73.8%` | `3,217 B` | `44b (14d)` | `2.4K / 15.8K / 13.2K / 0` | `true / true` |
| `Comm4_Sq(2)` | `warp32_4t` | `6,735` | `269.41` | **`31.46 ms`** | **`1.64×`** | `1,804` | `7.29` (`22.8%`) | **`32`** | `73.8%` | `3,146 B` | `44b (14d)` | `2.3K / 15.9K / 13.4K / 0` | `true / true` |
| `Comm4_Sq(3)` | `seq_1t` | `98,337` | `539.40` | `2,297.90 ms` | — | `194,606` | `1.00` (`100%`) | `1` | `74.4%` | `4,559 B` | **`158b (48d)`** | `34.2K / 287.8K / 207.7K / 55.1K` | `true / true` |
| `Comm4_Sq(3)` | `warp32_1t` | `98,337` | `538.47` | `2,255.05 ms` | — | `14,832` | **`13.12` (`41.0%`)** | **`32`** | `74.4%` | `4,596 B` | **`158b (48d)`** | `28.9K / 288.7K / 207.7K / 54.8K` | `true / true` |
| `Comm4_Sq(3)` | `warp64_1t` | `98,337` | `538.51` | `2,278.25 ms` | — | **`12,042`** | **`16.16` (`25.3%`)** | **`64`** | `74.4%` | `4,594 B` | **`158b (48d)`** | `30.2K / 288.9K / 207.7K / 54.8K` | `true / true` |
| **`Comm4_Sq(3)`** | **`warp32_4t`** | **`98,337`** | `580.98` | **`1,039.60 ms`** | **`2.17×`** | `33,800` | `5.76` (`18.0%`) | **`32`** | `74.4%` | **`3,817 B`** | **`158b (48d)`** | `36.1K / 288.5K / 212.8K / 55.3K` | **`true / true`** |

> **Worker Offload on 4T `[实测]`**: On `SqAltF0F1(5)` `warp32_4t`, OS workers executed `8,561 / 9,014` (`95.0%`) of dispatched `IOMsg` queries; on `Comm4_Sq(3)` `warp32_4t`, OS workers executed `45,470 / 49,682` (`91.5%`) of dispatched queries while `CTL_TRANS` served `133,102` lock-free cache hits and write-once shortcuts served `458,195` hits.

### 4.3 `RepMod` (`FC6/10_4step`), `DeadFan(4, 16, 64)`, `RC2^40`, and `Omega(100k)` `[实测]`

| Benchmark | Mode | `u` | `L1/u` | Wall Time | Wavefronts | EAL Hit% | No-IO L0% | Bytes / `u` | Max BitLen | Peak `L0 / L0Bk / Rope / Bit` | Leak0 / ZeroAlloc |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|
| `FC6_4step` | `warp32_1t` | `539` | `129.00` | **`1.96 ms`** | `731` | `1.1%` | `75.3%` | `2,351 B` | `25b (8d)` | `248 / 74 / 964 / 862` | `true / true` |
| `FC10_4step` | `warp32_1t` | `779` | `142.46` | **`3.22 ms`** | `1,085` | `0.7%` | `75.2%` | `2,390 B` | `41b (13d)` | `366 / 113 / 1,431 / 1,317` | `true / true` |
| `DeadFan(4)` | `warp32_1t` | `860` | `160.32` | `4.45 ms` | `1,057` | `8.6%` | `72.3%` | `2,632 B` | `15b (5d)` | `288 / 120 / 1,150 / 1,359` | `true / true` |
| `DeadFan(16)` | `warp32_1t` | `1,844` | `89.98` | `5.44 ms` | `1,708` | `15.9%` | `71.3%` | `1,871 B` | `15b (5d)` | `988 / 313 / 1,406 / 1,417` | `true / true` |
| `DeadFan(64)` | `warp32_1t` | `5,780` | **`48.47`** | **`9.89 ms`** | `3,663` | **`20.9%`** | `70.7%` | `1,415 B` | `15b (5d)` | `3,497 / 937 / 2,496 / 1,472` | `true / true` |
| `RC2^40` | `warp32_1t` | `576` | `114.31` | **`1.74 ms`** | `824` | `8.2%` | `75.4%` | `2,070 B` | `42b (13d)` | `372 / 88 / 919 / 971` | `true / true` |
| **`Omega(100k)`** | **`warp32_1t`** | **`100,000`** | **`28.00`** | **`70.36 ms`** | `116,669` | **`37.5%`** | **`75.0%`** | **`1,093 B`** | `15b (5d)` | **`12 / 4 / 16 / 1`** *(strict $O(1)$!)* | **`true / true`** |

### 4.4 Head-to-Head vs Heap-Based `in4in_fused_rs_v02` (`Sprint 26`) `[实测]`

| Benchmark | `in4in_fused_rs_v02` (Heap `Arc`/`Mutex`) | `in4in_gpu_slab_rs` (Flat `u32` Slabs) | Speedup |
|---|---:|---:|---:|
| `SqAltF0F1(4)` `1T -> 4T` | `387.0 ms -> 207.8 ms` | **`43.3 ms -> 23.8 ms`** | **`8.9×` (1T) / `8.7×` (4T)** |
| `SqAltF0F1(5)` `1T -> 4T` | `2,414.1 ms -> 1,289.8 ms` | **`267.2 ms -> 140.6 ms`** | **`9.0×` (1T) / `9.2×` (4T)** |
| `Comm4_Sq(2)` `1T -> 4T` | `482.9 ms -> 245.0 ms` | **`51.7 ms -> 31.5 ms`** | **`9.3×` (1T) / `7.8×` (4T)** |
| `Comm4_Sq(3)` `1T -> 4T` *(cold)* | `3,695 ms -> 2,028 ms` *(bench: `17.97s -> 9.30s`)* | **`2,255 ms -> 1,040 ms`** | **`1.64×`–`1.95×` cold** (*`8.0×–8.9×` vs bench-all*) |
| `FC6_4step` / `FC10_4step` `1T` | `6.22 ms` / `13.55 ms` | **`1.96 ms` / `3.22 ms`** | **`3.17×` / `4.21×`** |
| `DeadFan(64)` `1T` | `34.26 ms` | **`9.89 ms`** | **`3.46×`** |
| `RC2^40` `1T` | `16.7 ms` | **`1.74 ms`** | **`9.60×`** |
| `Omega(100k)` `1T` | `229.58 ms` (`max_live_memo=17`) | **`70.36 ms`** (`peak_ropes=16, bits=1`) | **`3.26×`** |

---

## 5. GPU (CUDA / WGSL / Vulkan) & LC-IC ASIC / FPGA Hardware Mapping Blueprint

Why does `in4in_gpu_slab_rs` bridge the gap between optimal $\lambda$-calculus sharing (with `$> 10^{182}$`-bit symbolic bookkeeping) and real GPU / LC-IC silicon? Because **every single pointer, allocator, hash table, and synchronization primitive in `IN4IN-HW` is already lowered to fixed-width POD arrays and 32/64-bit atomics**.

```mermaid
flowchart LR
    subgraph L0["Layer-0 Warps / LC-IC Core Array (32B L0Slot SSBO / SRAM)"]
        W0["Disjoint Wavefront Scheduler<br/>(W = 32 / 64 lanes)"]
        EAL["EAL Fast-Path Lanes<br/>(bk_handle == 0, ZERO L1 traffic)"]
        BK["Non-EAL Lanes<br/>(L0BkSlot 32B + WaitBeta/WaitPair)"]
        W0 --> EAL
        W0 --> BK
    end

    subgraph IO["S8S-IO Lock-Free Channels (32B IOMsg Vyukov Rings)"]
        REQ["req_ring (IO_PAIR / IO_BETA)"]
        ACK["ack_ring (ACK_TRUE / ACK_FALSE)"]
    end

    subgraph L1["Layer-1 Persistent Warps / Co-Processor (64B SoA Slabs)"]
        ROPE["L1RopeSlot (64B) + ZEntry (32B) + BasePt (8B)"]
        BITS["L1BitSlot (64B) + L1BitAuxSlot (64B) + BigLimbSlot (64B)"]
        CTL["CTL_MEMO (AtomicU64 CAS) | CTL_TRANS (Seqlock) | CTL_ERA (Treiber Free-List)"]
        ROPE <--> BITS
        ROPE <--> CTL
        BITS <--> CTL
    end

    BK -->|"32B IOMsg push"| REQ
    REQ -->|"Warp pop"| L1
    L1 -->|"32B ACK push"| ACK
    ACK -->|"Wake Wait slot"| W0
```

### 5.1 Direct Buffer / SRAM Mapping Table

| `in4in_gpu_slab_rs` Structure | CUDA / WGSL / Vulkan Binding | LC-IC ASIC / FPGA Mapping | Coalescing / Hardware Property |
|---|---|---|---|
| `l0_slots: Vec<L0Slot>` (`32B`) | `@group(0) @binding(0)` `storage, read_write` `array<L0Slot>` | Dual-port Banked SRAM (256-bit line = 1 `L0Slot` per cycle) | **4 contiguous `L0Slot`s = 128B GPU L1/L2 cache line** (1 warp memory transaction per 4 active nodes). |
| `l0_bk: Vec<L0BkSlot>` (`32B`) | `@group(0) @binding(1)` `storage, read_write` `array<L0BkSlot>` | Cold Scratchpad / HBM Bank | Untouched (`0` bandwidth) whenever `bk_handle == 0` (**`48.7%`** of `tests_eal` and **`37.5%`** of `Omega(100k)`!). |
| `req_ring` / `ack_ring` (`32B` `IOMsg`) | Lock-free ring SSBOs (`atomic<u32>` / `atomic<u64>` `seq`) | Hardware AXI-Stream / On-Chip NoC FIFOs | Decouples Layer-0 reduction latency from Layer-1 `Pure-F^+` query latency; matches S8S `CHAN/IO` actor semantics. |
| `ropes: Vec<L1RopeSlot>` (`64B`) | `@group(1) @binding(0)` `array<L1RopeSlot>` | Banked L1 Rope SRAM + Atomic RC ALU | 1 cache line/slot; `shortcut_idx` & `base_pt_idx` use single 32-bit `atomicCAS` (`0 -> 1 -> idx+2`). |
| `bits.hot` (`64B`) + `bits.aux` (`64B`) | Separate SoA SSBOs at identical `u32` index | Split Hot/Cold SRAM banks | Hot `verify_overlap` / `head64` / `h1, h2` / inline `u128` `len` reads touch **only** `bits.hot` (1 cache line), bypassing `bits.aux` until needed. |
| `big_limbs: Vec<BigLimbSlot>` (`64B`) | `@group(1) @binding(3)` `array<BigLimbSlot>` | Overflow Limb SRAM Pool | Zero overhead for `< 2^{128}` bit streams; seamlessly chains `384b`/slot for `$> 10^{182}$`-bit streams (`55K` peak slots on `Comm4_Sq(3)`, `0` leaks). |
| `CTL_MEMO` (`Vec<AtomicU64>`) | Global open-addressed `atomicCAS` hash table (`64b` entry) | TCAM / Set-Associative Content-Addressable SRAM | Zero locks, zero `HashMap`, bounded `MEMO_MAX_PROBE = 64` linear probe window (coalesced within 4 cache lines!). |
| `CTL_TRANS` & `CTL_DROP` | 2-way seqlock-verified flat SSBOs | Direct-Mapped / 2-Way Victim Cache | Monotonic 64-bit `uid` makes reads ABA-safe without atomic RC increments on cache hits. |

### 5.2 Warp Execution Model & Divergence Elimination

1. **Divergence-Free Layer-0 Wavefronts (`W = 32` / `64`)**:
   - Active pairs are packed into vertex-disjoint batches (checking each pair's `<= 6`-slot 1-hop neighborhood via a warp-level ballot/hash bloom filter on GPU).
   - **Rule-Bucketing by `(tag_a, tag_b, bk_handle == 0)`**: On a GPU, sorting the active queue by `(ta, tb)` before dispatch puts all `bk_handle == 0` EAL `Lam >< App` / `Dup >< Dup` / `Era` redexes into uniform warps with **zero branch divergence** and **zero Layer-1 memory accesses**. Even without sorting, our measured `l0_no_io_hit_rate` is **`70.7%–75.4%`** across all non-EAL benchmarks!
2. **Asynchronous S8S-IO Persistent Kernels (CUDA Cooperative Groups / WGSL Workgroup Loops)**:
   - Layer-0 SMs / LC-IC cores push 32-byte `IOMsg` packets to `req_ring` and immediately resume firing other disjoint redexes while `WaitBeta`/`WaitPair` sits inert in `l0_slots`.
   - Layer-1 SMs (or an attached RISC-V/FPGA co-processor in a hybrid LC-IC ASIC) pop `IOMsg` packets, share `CTL_MEMO` / `CTL_TRANS` lock-freely, and push 32-byte `ACK` packets to `ack_ring`.
   - As measured on `SqAltF0F1(5)` and `Comm4_Sq(3)`, `91.5%–95.0%` of all non-trivial Layer-1 queries execute completely off-core on workers with **`1.90×–2.17×` wall-clock speedup** on 4 host cores and **zero `Mutex`/`Condvar` contention**.

### 5.3 Transparent Engineering Boundaries & Next Hardware Step

- **Readback Remains Host-Side**: `IN4INHwMachine::readback()` builds a standard de Bruijn `TermArena` for exact BLC verification and is intentionally outside the zero-heap GPU reduction loop (on a GPU/ASIC, readback runs once after halt via DMA of the surviving `L0Slot` / `L1RopeSlot` slabs).
- **Future GPU Upgrade — Flat Open-Addressed `CTL_ZMEMO` Hash Index**: In `v0.1.0`, per-rope `ZEntrySlot` chains use a lock-free Treiber linked list (`ZENTRY_MAX_CHAIN = 4096`), which handles `Comm4_Sq(3)` (`u = 98,337`) in **`1.04 s` (4T)** with `1.19M` peak ZEntries (`0` leaks), whereas even larger `SqAltF0F1(6)` (`u = 68,661`, deep repeated `s`-queries per rope) would benefit from replacing the per-rope linked list with a flat open-addressed `(rope_idx, s_in_rev)` hash table (`CTL_ZMEMO`) for strict $O(1)$ lookup regardless of distinct `s`-slot cardinality — a drop-in swap preserving the exact 64B `L1RopeSlot` and 32B `ZEntrySlot` widths.
- **WGSL/WebGPU 64-Bit Atomic Note**: CUDA (`atomicCAS(unsigned long long*)`), Vulkan (`VK_KHR_shader_atomic_int64`), and Metal 3.2 natively support 64-bit atomics used by `CTL_MEMO` and ABA-tagged Treiber free-lists; for strict 32-bit-only WGSL, the 64-bit `CtlMemoTable` bucket splits cleanly into a 32-bit lock-bit + `u32` slot index (using `L1RopeSlot.hash` for verification) and Treiber free-lists become per-workgroup ring buffers.
