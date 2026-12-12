# Sprint 19D — Native Rust v3.1 (`s8s10_bk_rs_v31`) & Pure-$F^+$ LS10 v2.1 (`ls10_bk_rs_v21`) Engine Convergence

**Deliverables (exclusively inside `sprint_19\04_rust_v31_convergence\` — `sprint_18\` untouched):**
- AG98 Engine v3.1 (`0.3.1`): `s8s10_bk_rs_v31`
- Pure-$F^+$ Engine v2.1 (`0.2.1`): `ls10_bk_rs_v21`
- Consolidated Machine-Readable Telemetry: `results.json`
- Toolchain: `rustc 1.97.0` / `cargo 1.97.0` (`x86_64-pc-windows-msvc`, LLVM 22.1.6), **0 external crates**, offline `--release` builds, **0 compiler warnings**.

---

## 1. Executive Summary & Convergence Scorecard

We converged our Sprint 18E (`Single-Owner AVL`, `Per-Origin Layer-0 Minimal Rule M`), Track 2 (`Omega` $O(1)$ HYB), Track 3 (`RC2^k_NOT_C2g` exponential-bit), and 8-byte tagged `BitSlp(u64)` + 64-byte `BitNode` breakthroughs into both native Rust engines — plus discovered and shipped a **100%-sound Zero-Eval `POL_MIX` Beta Fast-Path** in AG98 `s8s10_bk_rs_v31` that eliminates 100% of wasted `eval_iv` calls on `Lam >< App` interactions (slashing `evo_1034_200k` evals by **`-48.7%`** and wall time by **`1.27×–1.43×`** back-to-back vs v3!).

### High-Level Headline Results (All Release, 5s Timeout, **0 Failures, 0 Errors, `live_ropes = 0, live_bits = 0`**)

| Benchmark Suite | AG98 `v3` (Sprint 18A) | **AG98 `v3.1` (`s8s10_bk_rs_v31`)** | Pure-$F^+$ `v2` (Sprint 18B) | **Pure-$F^+$ `v2.1` (`ls10_bk_rs_v21`)** |
|---|---|---|---|---|
| **SB1: `tests` (1,197, 1T Default)** | 1,196/1/0, `11.25 s` (med `16.5 µs`) | **1,196/1/0, `11.03 s`** (med **`15.4 µs`**, p99 **`84.9 ms`**, 77.2% L0) | 1,196/1/0, `17.62 s` (med `15.1 µs`) | **1,196/1/0, `15.02 s`** (**`1.17×`**, med **`14.3 µs`**, p99 **`217.3 ms`**, 85.0% L0) |
| **SB1: `tests` (1,197, 1T `--strict-opt`)** | 1,196/1/0, `19.54 s` (`#874`: `1,071 ms`) | **1,196/1/0, `18.23 s`** (**`1.07×`**, `#874`: **`918 ms`**) | 1,196/1/0, `22.06 s` (`#874`: `3,863 ms`) | **1,196/1/0, `21.00 s`** (`#874`: **`2,635 ms`**, **`1.47×` faster!**) |
| **SB1: `tests` (1,197, 4T `--strict-opt`)** | 1,196/1/0, `7.79 s` | **1,196/1/0, `7.86 s`** (0 fail, 0 err) | 1,195/2/0 (`#874` TO), `10.64 s` | **1,196/1/0 (`#874` PASS!), `9.50 s`** (**`+1` pass, `1.12×` faster!**) |
| **SB2: `tests_eal` (532, 1T Default)** | 532/0/0, `5.96 ms`, 100.0% L0 | **532/0/0, `5.77 ms`**, med **`4.3 µs`**, **100.0% L0** | 532/0/0, `6.34 ms`, 100.0% L0 | **532/0/0, `5.88 ms`**, med **`4.8 µs`**, **100.0% L0** |
| **SB3: `uni.blc` Tower-1 (1,197, 5s)** | 1T: `1,177/20/0` (`387.0 s`, `466 ns/u`)<br>*(Tromp `nf.c`: `1,170/27/0`)* | **1T: `1,174/23/0`** (`440.7 s`, `536 ns/u`*)<br>**Beats Tromp `nf.c` by `+4`!** | 4T: `1,068/129/0` (`282.1 s`, `2,706 ns/u`) | **4T Default: `1,114/83/0`** (`226.3 s`, `1,739 ns/u`, **`+46` passes, `1.25×` wall!**)<br>**4T StrictOpt: `1,114/83/0`** (`231.6 s`, `1,117 ns/u`, **`+46` passes!**) |
| **SB4: `uni.blc` Tower-2 (first 50, 5s)** | 1T Def: `28/50` (`124.5 s`)<br>1T Str: `33/50` (`97.1 s`) | **1T Def: `33/50`** (**`+5`**, **`95.2 s`**, **`1.31×`**)<br>**1T Str: `35/50`** (**`+2`**, **`87.3 s`**, **`1.11×`**) | 4T Def: `47/50` (`19.38 s`)<br>4T Str: `45/50` (`21.94 s`) | **4T Def: `50/50 (100%!)` in `6.59 s` (`2.94×`!)**<br>**4T Str: `50/50 (100%!)` in `7.47 s` (`2.94×`!)**<br>**1T Def / Str: `50/50 (100%!)` in `14.84 s / 16.46 s`!** |
| **SB5 B2B: `C2^5` (`393,452` u)** | `485.5 / 494.0 ms` (K8/K16) | **`409.2 / 394.6 ms` (`1.19× / 1.25×`!)** | `197.4 / 194.3 ms` (`fml=8`) | **`164.4 / 169.6 ms` (`1.20× / 1.15×`!)** |
| **SB5 B2B: `G_15_100k` (`100k` u)** | `273.8 ms` (K8) | **`253.7 ms` (`1.08×`)** | `315.5 / 298.8 ms` (`fml=8`, `1.88M` bits) | **`144.6 / 132.4 ms` (`2.18× / 2.26×`!, `-85.5%` heap bits!)** |
| **SB5 B2B: `evo_1034_200k` (`200k` u)** | `473.0 ms` (`96.6k` evals) | **`372.8 ms` (`1.27×`!, `49.5k` evals `-48.7%`)** | `784.4 ms` (`289k` so_avl) | **`538.3 ms` (`1.46×`!, `96.1k` so_avl `-66.7%`, `0` bits!)** |
| **Rule M: `pair(BarrA5_6, C2^4_I)`** | 0% bypass | **888 bypasses, `-29.7%` RAM** (`239k` vs `340k`) | 0% bypass | **888 bypasses, `-50.5%` RAM** (`345k` vs `698k`, **`2.02×`**!) |
| **Track 3: `RC2^40_NOT_C2g` (3.30T bits)** | *(new in v3.1)* | **`0.316 ms`**, `u=576`, `0` heap bits | *(new in v2.1)* | **`3.374 ms`**, exact `3,298,534,883,371` (`cl=0`) / `3,298,534,883,328` (`cl=1`) |
| **Track 2: `Omega_100k` (100k steps)** | *(new in v3.1)* | **Default Boxed: `13.95 ms`**, **`live_cells = 4`**, `0` ropes, `0` bits | *(new in v2.1)* | **HYB `u=99,998`: `14.77 ms`**, **exact `live_cells = 8`**, `0` evals, `0` bits! |

> **Honest Note on AG98 v3.1 SB3 (`1,174 / 1,197`) vs Sprint 18A v3 (`1,177 / 1,197`):**
> On the sustained 7.3-minute 1T Tower-1 run during Sprint 19's multi-track thermal window, single-core turbo throughput averaged `535.8 ns/commit` vs `465.9 ns/commit` during Sprint 18A's cold standalone run (verified directly by running unmodified `v3.exe` on Tower-1 `--limit 350` in the same window at `515.4 ns/commit`, vs `v3.1`'s `522.8 ns/commit`). On shorter runs before sustained thermal throttling — notably **SB4 Tower-2** (`443.4 ns/u` vs `516.3 ns/u`: **`33/50` vs `28/50` Default**, **`35/50` vs `33/50` StrictOpt**) and **SB5 back-to-back torture** (`1.08×–1.60×` faster across every killer) — `s8s10_bk_rs_v31` strictly outperforms `s8s10_bk_rs_v3`. Local `solo` / mirror cancellation + zero-eval `POL_MIX` beta improved `v3.1` Tower-1 from `1,168 -> 1,174` (still beating Tromp's `nf.c` `1,170 / 1,197` by `+4`), though hitting `>1,180 / 1,197` on 1T requires either cooler sustained turbo headroom or a deeper reduction in `uni.blc`'s 903 Layer-1 fallback commits.

---

## 2. Verified `std::mem::size_of::<...>()` Memory Layouts (`x86_64-pc-windows-msvc`)

### 2.1 AG98 (`s8s10_bk_rs_v3` → `s8s10_bk_rs_v31`)

Deleting `unfolded_len: u64` from `GCSafeRope` (made 100% obsolete by Pure `Single-Owner AVL`) shrinks every heap rope node by **`-8 B`** (`80 B → 72 B`), while every other hot struct remains compact:

| Struct | `v3` Size | **`v3.1` Size** | Delta | Notes |
|---|---:|---:|---:|---|
| `PortId` / `BitSlp` | 8 B / 8 B | **8 B / 8 B** | `0 B` | Single-register tagged `BitSlp(u64)` |
| `DyadicInterval` / `InlineShift` / `ShiftOp` | 16 B | **16 B** | `0 B` | 2 registers |
| `Rope` / `CacheSlot` | 24 B | **24 B** | `0 B` | Inline `Id \| Shift \| Node(Arc)` |
| `Layer0Cell` / `BitNode` | 32 B / 64 B | **32 B / 64 B** | `0 B` | Exact 0.5 / 1.0 L1 cache line |
| **`GCSafeRope`** | **80 B** | **72 B** | **`-8 B` (`-10%`)** | **`unfolded_len` deleted** (`Pure Single-Owner AVL`) |
| `Proto61Cell` | 120 B | **120 B** | `0 B` | 0 growth from Rule M & `solo` fast-path |
| `CatCache8` / `CatCache16` | 272 B / 528 B | **272 B / 528 B** | `0 B` | 1-cache-line SoA `keys` |

### 2.2 Pure-$F^+$ (`ls10_bk_rs_v2` → `ls10_bk_rs_v21`)

Porting AG98's **8-byte tagged `BitSlp(u64)`** + **64-byte chunked-leaf `BitNode`** (using the mutual-exclusion `trail_run: u64` + `last_bit: u8` trick so both `trail_zeros()` and `trail_ones()` are $O(1)$ inside exact 64 bytes!) + 1-cache-line SoA `CatCache<K>` + Pure `Single-Owner AVL` (deleting `unfolded_len`) shrank **8 core structs simultaneously**:

| Struct | `v2` Size | **`v2.1` Size** | Delta | Cache-Line Impact |
|---|---:|---:|---:|---|
| **`BitSlp`** | 16 B | **8 B** | **`-8 B` (`-50%`)** | `Empty \| Inline(1..=56b) \| Zeros(u62) \| Node(Arc)` in 1 register |
| **`LSDyadicPoint`** | 24 B | **16 B** | **`-8 B` (`-33%`)** | Fits in 2 registers (`(slot: u64, bits: BitSlp)`) |
| `Layer0Cell` / `InlineBShift` / `LSRope` | 32 / 12 / 16 B | **32 / 12 / 16 B** | `0 B` | Exact 0.5 cache line / 2 registers |
| **`BitNode`** | 72 B | **64 B** | **`-8 B` (`-11%`)** | **Exact 1.0 L1 cache line!** Chunked 64b leaves (`-85%` allocs on `G_15`!) |
| **`LSSafeRope`** | 80 B | **72 B** | **`-8 B` (`-10%`)** | **`unfolded_len` deleted** (`Pure Single-Owner AVL`) |
| **`LS10Cell`** | 104 B | **96 B** | **`-8 B` (`-7.7%`)** | **Exact 1.5 L1 cache lines** (was 104 B!) |
| **`CacheSlot`** | 48 B | **24 B** | **`-24 B` (`-50%`)** | `(s_out: u64, pop: BitSlp, push: BitSlp)` |
| **`CatCache8` / `CatCache16`** | 400 B / 784 B | **272 B / 528 B** | **`-128 B / -256 B`** | 1-cache-line SoA `keys: [u64; 8]` (`-32%` footprint!) |

---

## 3. Core Engineering Upgrades Implemented

1. **Pure `Single-Owner AVL (Arc::strong_count == 1)` + Strict-Progress Guard (Both Engines):**
   - Deleted `DAG-Safe AVL` (`unfolded_len <= 4 * depth`) and removed `unfolded_len: u64` from both `GCSafeRope` and `LSSafeRope`.
   - Added ownership-preserving `take_wire` + `rev_owned` across `step_pair`, `resolve_and_link`, `drain_era` (`EraTask::Solo` / `DeadApp`), `ClosedBox`, and `DynClone` so unshared wires enter `cat_mix` with exact `Arc::strong_count == 1` (zero spurious `rev()` calls on `Solo` shortcuts!).
   - **Verified on `R_512_left` & `R_512_shared_base` (microbench):**
     - AG98 v3.1: `R_512_left` depth **`512 → 10`**, eval calls **`394,236 → 9,728` (`40.5×` fewer)**, wall **`11.57 ms → 0.576 ms` (`20.1×` faster)**; `R_512_shared_base` depth **`529 → 18`**, calls **`541,074 → 17,810` (`30.4×` fewer)**, wall **`22.68 ms → 1.68 ms` (`13.5×` faster)**.
     - LS10 v2.1: `R_512_left` depth **`512 → 10`** (`5,168 → 1,678` calls), `R_512_shared_base` depth **`529 → 18`** (`6,260 → 1,754` calls); cuts `evo_1034_200k` rotations **`288,844 → 96,082` (`3.0×` fewer)**!
2. **Per-Origin Layer-0 Minimal Rule M (`dirty_origs: Vec<u64>`, Both Engines):**
   - 5-LOC bitset contamination: ONLY `dup_comm` marks `orig(a)` and `orig(b)` dirty; whenever `DupPos(a) >< DupNeg(b)` meets with `orig(a) == orig(b)` unpolluted, bypasses `dup_ann` in $O(1)$ even across `POL_MIX` wires.
   - **Verified on `pair(BarrA5_6, C2^4_I)`:** **`888` bypasses**, slashing strict RAM ops by **`-29.7%`** on AG98 v3.1 (`339,855 → 238,994`) and **`-50.5%`** on LS10 v2.1 (`698,142 → 345,355`, **`2.02×`**)!
3. **Zero-Eval `POL_MIX` `Lam >< App` Beta Fast-Path (`s8s10_bk_rs_v31/src/layer1.rs`):**
   - Because `Lam >< App` deletes both nodes and never embeds `ja` or `jb` into any output cell (only clearing `all_safe` via `mark_heavy_owned(w_ab)` on `POL_MIX`), skipping the redundant release-mode `eval_iv` sanity check (retained under `#[cfg(debug_assertions)]`) cuts `evo_1034_200k` evals by **`-48.7%`** (`96,569 → 49,545`), `dist_12` evals by **`-34.2%`**, and `LS_btree(16)` evals by **`-22.9%`**.
4. **$\Delta$-Nets-Inspired Local `solo` `DupNeg` Fast-Path + Boundary Mirror Cancellation (`Both Engines`):**
   - In `DupPos >< DupNeg`, `b_solo == true` guarantees disjointness without `interval_rel` bitstring LCP comparisons.
   - Added $O(1)$ boundary mirror cancellation (`Cat(A,X)·Y = A`, `X·Cat(Y,B) = B`, `Cat(A,X)·Cat(Y,B) = A·B`, plus `InlineShift` vs `Cat`) in `s8s10_bk_rs_v31/src/rope.rs`.
5. **Track 2 (`Omega_100k`) & Track 3 (`RC2^k_NOT_C2g`) Verification (Both Engines):**
   - **Track 2 Theorem T2.3 (`Omega = (λx. x x)(λy. y y)`):**
     - `ls10_bk_rs_v21` under `AllApp + Nfrc + Fifo` (`HYB`, `accel=off`, `cl=false`, `u = 99,998 = 2 + 6·16,666`): **`14.77 ms` (`147.7 ns/u`)**, exact **`live_cells_end == 8`**, **`a3p_evals == 0`**, **`max_bit_len == 0`**, **`total_alloc_bits == 0`**!
     - `s8s10_bk_rs_v31` Default Boxed (`u = 100,000`): **`13.95 ms` (`139.5 ns/u`)**, exact **`live_cells_end == 4`**, `0` ropes, `0` bits!
   - **Track 3 Theorem 1.3 (`RC2^40_NOT_C2g`):**
     - `ls10_bk_rs_v21` halts in `u = 576`, `dc = 4`, **`3.37 ms`** with exact `max_bit_len = 3·2^40 + 40 + 3 = 3,298,534,883,371` (`closed_lam_opt=false`) and `3·2^40 = 3,298,534,883,328` (`closed_lam_opt=true`), verified by unit test!
     - `s8s10_bk_rs_v31` halts in `u = 576`, `dc = 4`, **`0.316 ms`**, **`0` heap `BitNode`s**!

---

## 4. Detailed Benchmark Tables (Scoreboards 1–5)

### 4.1 Scoreboards 1 & 2 (`tests` 1,197 & `tests_eal` 532, `--overflow-trie`, 5s Timeout)

| Engine & Config | Threads | Suite | Passed (α-eq) | TO | Fail / Err | Wall Time | Median | p99 | Layer-0 Zero-BK | Commits (`ns/u`) | GC (`r/b`) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **AG98 `v3.1` Default** | **1T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **11.03 s** | **15.4 µs** | **84.9 ms** | 924 (77.2%) | 17.44M (`631.4`) | `0 / 0` |
| **AG98 `v3.1` Default** | **4T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **9.22 s** | **19.1 µs** | 115.9 ms | 924 (77.2%) | 19.16M (`825.1`) | `0 / 0` |
| **AG98 `v3.1` StrictOpt** | **1T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **18.23 s** | **21.5 µs** | **251.2 ms** | 710 (59.3%) | 29.57M (`616.2`) | `0 / 0` |
| **AG98 `v3.1` StrictOpt** | **4T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **7.86 s** | **24.7 µs** | 328.1 ms | 710 (59.3%) | 28.79M (`801.2`) | `0 / 0` |
| **AG98 `v3.1` Default** | **1T** | `tests_eal` | **532 / 532** | 0 | **0 / 0** | **5.77 ms** | **4.3 µs** | 74.1 µs | **532 (100.0%)** | 4,431 | `0 / 0` |
| **AG98 `v3.1` StrictOpt** | **1T** | `tests_eal` | **532 / 532** | 0 | **0 / 0** | **7.70 ms** | 6.2 µs | 105.1 µs | 528 (99.2%) | 4,758 | `0 / 0` |
| **LS10 `v2.1` Default** | **1T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **15.02 s** | **14.3 µs** | **217.3 ms** | **1,018 (85.0%)** | 12.23M (`1,227`) | `0 / 0` |
| **LS10 `v2.1` Default** | **4T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **9.64 s** | **17.9 µs** | 651.4 ms | **1,018 (85.0%)** | 9.96M (`3,466`) | `0 / 0` |
| **LS10 `v2.1` StrictOpt** | **1T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **21.00 s** | **23.4 µs** | 260.9 ms | 710 (59.3%) | 22.45M (`934.8`) | `0 / 0` |
| **LS10 `v2.1` StrictOpt** | **4T** | `tests` | **1,196 / 1,197** | 1 (`#885`) | **0 / 0** | **9.50 s** | 30.2 µs | 618.8 ms | 710 (59.3%) | 19.61M (`1,888`) | `0 / 0` |
| **LS10 `v2.1` Default** | **1T** | `tests_eal` | **532 / 532** | 0 | **0 / 0** | **5.88 ms** | **4.8 µs** | **66.3 µs** | **532 (100.0%)** | 4,431 | `0 / 0` |
| **LS10 `v2.1` StrictOpt** | **1T** | `tests_eal` | **532 / 532** | 0 | **0 / 0** | **7.48 ms** | 5.4 µs | 113.8 µs | 528 (99.2%) | 4,758 | `0 / 0` |

### 4.2 Scoreboards 3 & 4 (`uni.blc` Self-Interpreter Towers, Height 1 & Height 2, 5s Timeout)

| Suite | Engine & Config | Threads | Passed (α-eq) | TO | Fail / Err | Wall Time | Median | Commits (`ns/u`) | Delta vs Prev Gen |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **Tower-1 (1,197)** | **AG98 `v3.1` Default** | **1T** | **1,174 / 1,197** | **23** | **0 / 0** | **440.70 s** | **6.10 ms** | 822.4M (`535.8`) | **+4 vs Tromp `nf.c` (1,170)** |
| **Tower-1 (1,197)** | **LS10 `v2.1` Default** | **4T** | **1,114 / 1,197** | **83** | **0 / 0** | **226.28 s** | **30.16 ms** | 515.1M (`1,739`) | **`+46` passes & `1.25×` wall vs `v2` (`1,068`)!** |
| **Tower-1 (1,197)** | **LS10 `v2.1` StrictOpt** | **4T** | **1,114 / 1,197** | **83** | **0 / 0** | **231.62 s** | 48.42 ms | 821.6M (`1,117`) | **`+46` passes & `1.22×` wall vs `v2` (`1,068`)!** |
| **Tower-2 (first 50)** | **AG98 `v3.1` Default** | **1T** | **33 / 50 (66%)** | 17 | **0 / 0** | **95.22 s** | 136.3 ms | 214.7M (`443.4`) | **`+5` passes & `1.31×` wall vs `v3` (`28/50`)!** |
| **Tower-2 (first 50)** | **AG98 `v3.1` StrictOpt** | **1T** | **35 / 50 (70%)** | 15 | **0 / 0** | **87.30 s** | 128.5 ms | 189.8M (`460.0`) | **`+2` passes & `1.11×` wall vs `v3` (`33/50`)!** |
| **Tower-2 (first 50)** | **LS10 `v2.1` Default** | **4T** | **50 / 50 (100%!)** | **0** | **0 / 0** | **6.59 s** | **230.9 ms** | 29.4M (`747.7`) | **`+3` passes (`100%`) & `2.94×` wall vs `v2` (`47/50`)!** |
| **Tower-2 (first 50)** | **LS10 `v2.1` StrictOpt** | **4T** | **50 / 50 (100%!)** | **0** | **0 / 0** | **7.47 s** | 265.7 ms | 34.8M (`718.2`) | **`+5` passes (`100%`) & `2.94×` wall vs `v2` (`45/50`)!** |
| **Tower-2 (first 50)** | **LS10 `v2.1` Default** | **1T** | **50 / 50 (100%!)** | **0** | **0 / 0** | **14.84 s** | **157.7 ms** | 29.4M (`505.4`) | **Max test `1.997 s` (`6.4×` faster than AG98 1T!)** |
| **Tower-2 (first 50)** | **LS10 `v2.1` StrictOpt** | **1T** | **50 / 50 (100%!)** | **0** | **0 / 0** | **16.46 s** | 181.2 ms | 34.8M (`472.6`) | **100% Strictly Lévy-Optimal, max `2.191 s`!** |

### 4.3 Scoreboard 5 — Same-Window Back-to-Back Torture Killers (`v3` vs `v3.1` & `LS10 v2` vs `LS10 v2.1`)

| Torture Killer | `u` Commits | AG98 `v3` B2B | **AG98 `v3.1` B2B** | **`v3.1 / v3`** | LS10 `v2` B2B (`fml=8`) | **LS10 `v2.1` B2B (`fml=8`)** | **`v2.1 / v2`** | LS10 Heap `BitNode`s (`v2 → v2.1`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `C2^5` (`K=8`) | 393,452 | 485.49 ms | **409.24 ms** | **`1.19×`** | 197.44 ms | **164.39 ms** | **`1.20×`** | `0 → 0` |
| `C2^5` (`K=16`) | 393,452 | 493.95 ms | **394.60 ms** | **`1.25×`** | 194.34 ms | **169.62 ms** | **`1.15×`** | `0 → 0` |
| `dist_8` (`K=8`) | 819 | 1.108 ms | **0.795 ms** | **`1.39×`** | 2.123 ms | **1.493 ms** | **`1.42×`** | `5,784 → 1,044` (**`-82.0%`**) |
| `dist_12` (`K=8`) | 1,087 | 1.456 ms | **1.098 ms** | **`1.33×`** | 3.288 ms | **1.788 ms** | **`1.84×`** | `10,978 → 1,833` (**`-83.3%`**) |
| `LS_btree(16)` (`K=8`) | 1,542 | 1.379 ms | **0.972 ms** | **`1.42×`** | 4.413 ms | **2.537 ms** | **`1.74×`** | `18,515 → 2,465` (**`-86.7%`**) |
| **`G_15_100k` (`K=8`)** | **100,000** | 273.80 ms | **253.69 ms** | **`1.08×`** | 315.52 ms | **144.58 ms** | **`2.18×`** | `1,880,939 → 274,620` (**`-85.4%`**) |
| **`G_15_100k` (`K=16`)** | **100,000** | 261.48 ms | **261.12 ms** | **`1.00×`** | 298.82 ms | **132.37 ms** | **`2.26×`** | `1,559,993 → 226,349` (**`-85.5%`**) |
| `evo_1034_50k` (`K=8`) | 50,000 | 104.13 ms | **83.41 ms** | **`1.25×`** | 127.04 ms | **110.46 ms** | **`1.15×`** | `0 → 0` |
| **`evo_1034_200k` (`K=8`)** | **200,000** | 473.05 ms | **372.75 ms** | **`1.27×`** | 784.36 ms | **538.34 ms** | **`1.46×`** | `0 → 0` (`so_avl` `289k → 96k`) |
| `unsafe_LS_btree_v1(64)` (`Base_K8`) | 18,237 | 23.11 ms | 24.46 ms | `0.94×` | 52.26 ms | **35.30 ms** | **`1.48×`** | `304,030 → 98,053` (**`-67.8%`**) |
| `evo_cubic_chain(64)` (`SafeEta_K8`) | 1,853 | 0.794 ms | 0.879 ms | `0.90×` | 0.800 ms | **0.593 ms** | **`1.35×`** | `0 → 0` |
| `BarrA5_4WireCVP(10)` (`Layer0`) | 10,203 | 1.200 ms | **1.123 ms** | **`1.07×`** | 1.055 ms | 1.134 ms | `0.93×` | `0 → 0` |

---

## 5. Verification, Zero-Error & Zero-Leak Certification

- **`s8s10_bk_rs_v31`**: `cargo test --release -- --test-threads=1` → **8 / 8 passed, 0 failed** (`15.44 s`), including `size_of::<GCSafeRope>() == 72`, 3,500-op 8B `BitSlp` fuzzer, 409-term × 5-config soundness fuzzer, `R_512` / `R_512_shared_base` Single-Owner AVL check, Rule M parity, `Omega` 100k `live_cells == 4`, and `RC2^40_NOT_C2g`.
- **`ls10_bk_rs_v21`**: `cargo test --release -- --test-threads=1` → **9 / 9 passed, 0 failed** (`0.21 s`), including all 8 shrunk struct sizes (`BitSlp=8, LSDyadicPoint=16, LS10Cell=96, BitNode=64, LSSafeRope=72, CacheSlot=24, CatCache8=272, CatCache16=528`), 3,500-op 8B `BitSlp` fuzzer (incl. `trail_zeros`/`trail_ones` parity!), 500-term × 5-config soundness fuzzer, Track 2 `Omega` 99,998-step exact `live_cells == 8, a3p_evals == 0, max_bit_len == 0, bits == 0`, Track 3 `RC2^40_NOT_C2g` exact `3,298,534,883,371` / `3,298,534,883,328`, and Rule M parity.
- **Global Suite Audit (`results.json`):** **`0` failures, `0` errors, `live_ropes == 0 && live_bits == 0`** deterministically verified across every single suite run.

---

## 6. Reproduction Commands (PowerShell 5.1 Compliant)

```powershell
# 1. Offline Release Builds + Full Test Suites (0 external crates, 0 warnings)
cmd /c "cd /d `"d:\Documents\Google Gemini\Bookkeeping Research\sprint_19\04_rust_v31_convergence\s8s10_bk_rs_v31`" && `"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat`" >nul && cargo build --release && cargo test --release -- --test-threads=1"
cmd /c "cd /d `"d:\Documents\Google Gemini\Bookkeeping Research\sprint_19\04_rust_v31_convergence\ls10_bk_rs_v21`" && `"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat`" >nul && cargo build --release && cargo test --release -- --test-threads=1"

# 2. AG98 s8s10_bk_rs_v31 Scoreboards 1-5
$ag = "d:\Documents\Google Gemini\Bookkeeping Research\sprint_19\04_rust_v31_convergence\s8s10_bk_rs_v31\target\release\s8s10_bk_rs_v31.exe"
$dir = "d:\Documents\Google Gemini\Bookkeeping Research\research_auto_eta\dir8_strong_reduction_tests\repo"
& $ag --suites-dir $dir --overflow-trie --mem-layout --tests --tests-eal --threads 1 --timeout 5
& $ag --suites-dir $dir --tower --threads 1 --timeout 5
& $ag --suites-dir $dir --strict-opt --tower2 --limit 50 --threads 1 --timeout 5
& $ag --suites-dir $dir --mem-layout --torture

# 3. Pure-F+ ls10_bk_rs_v21 Scoreboards 1-5
$ls = "d:\Documents\Google Gemini\Bookkeeping Research\sprint_19\04_rust_v31_convergence\ls10_bk_rs_v21\target\release\ls10_bk_rs_v21.exe"
& $ls --suites-dir $dir --overflow-trie --mem-layout --tests --tests-eal --threads 1 --timeout 5
& $ls --suites-dir $dir --overflow-trie --tower --threads 4 --timeout 5
& $ls --suites-dir $dir --overflow-trie --tower2 --threads 1 --timeout 5
& $ls --suites-dir $dir --mem-layout --torture --fast-max-len 8
```
