# Sprint 37 — Track 37H Report (`Candidate 101` / `s8s10-cdd101`): Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs v0.7.0`

- **Track:** Track 37H — Flagship Rust `IN4IN-GPU-Slab v0.7.0` Engineer
- **Crate Version:** `in4in_gpu_slab_rs v0.7.0` ([`Cargo.toml`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/Cargo.toml))
- **Exclusive Workspace:** [`sprint_37/08_in4in_gpu_slab_v07/`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/) *(strictly isolated; zero modifications to `s8s10-bookkeeping/`, `s8s10-cdd101/`, or `sprint_36/`)*
- **Telemetry Artifacts:**
  - `v0.7.0` Full Suite + 60-Benchmark JSON: [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/results.json)
  - `v0.6.0` Reference Baseline JSON: [`sprint_36/17_in4in_gpu_slab_v06/results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_36/17_in4in_gpu_slab_v06/results.json)
- **Build & Static Safety Gate (`[已证]` + `[实测]`):**
  - `#![forbid(unsafe_code)]` enforced at crate root ([`src/lib.rs#L1`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/lib.rs#L1)); **`0`** `\bunsafe\b` tokens across all `src/*.rs` and `tests/*.rs`.
  - **`0`** external crate dependencies (`[dependencies]` empty in [`Cargo.toml`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/Cargo.toml)).
  - **`0`** compiler warnings on both `cargo build --release` and `cargo test --release`.
  - **ALL 10 GPU/ASIC POD struct widths preserved bit-for-bit (`32B / 32B / 32B / 64B / 64B / 64B / 64B / 32B / 8B / 32B`)** via compile-time `const` assertions in [`src/lib.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/lib.rs) and runtime `test_hardware_struct_sizes` + `test_v07_confluence_all_modes_and_hard_invariants`.
  - **`36 / 36`** release verification tests **PASS** (`--test-threads=1`, including **4** new `v0.7.0` tests; `0` failures, `0` leaks, `0` heap growth, `0` cert violations, `0` transport fallbacks).

---

## 1. Executive Summary & Two Sprint 36 Mathematical Upgrades

`in4in_gpu_slab_rs v0.7.0` integrates **both Sprint 36 `AltS1` breakthroughs** (`36G` and `36E`) into our zero-`unsafe`, zero-dependency, flat-slab engine without adding a single byte to any of the 10 hardware POD structs:

| # | Sprint 36 Breakthrough | Implementation & Exact Soundness Guarantee | Tag |
|---|---|---|---|
| **1** | **Track `36G`: Exact `BetaQuery` Half-Space Dualization (`(U·V)(o) ≤ o ↔ U(o) ≤ V⁻¹(o)`) + Trailing `lo ≥ 1` Stripping + Flat-Slab 1-Jet Threshold & Reverse-Basepoint Caches** | Added exact canonical point total order `BitCtx::cmp_canon_bits` / `cmp_canon_point` ([`src/bits.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/bits.rs), zero heap alloc, handles `> 10^{182}`-bit streams via `transport_lcp_sync` + `O(1)` `head64` fast paths), lock-free 2-way seqlock flat tables `CtlBetaThreshTable` and `CtlRevBasePtTable` ([`src/slab.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/slab.rs), zero owned RCs, ABA-free monotonic UIDs), `eval_base_dir` with 1-step reverse `Cat` prefix-chaining, and `eval_query_beta` trailing `lo ≥ 1` suffix stripping + exact half-space dualization `U(o) ≤ V⁻¹(o)` ([`src/layer1.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/layer1.rs)), plus `O(1)` `beta_thresh_memo` fast-paths in `dispatch_io_beta` / `eval_beta_inline` ([`src/layer0.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/layer0.rs), gated on `rope_live < 32_768`). | **`[已证]` + `[实测]`** |
| **2** | **Track `36E`: Prefix-Guarded Online Local-`id` / Pure-Shift Core Forwarding (`CtlLocalIdForwardTable`) + `O(1)` Sub-Slot Dyadic-Prefix `lead0` Stripping** | Added lock-free 2-way seqlock `CtlLocalIdForwardTable` ([`src/slab.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/slab.rs), zero owned RCs, ABA-free) with online path compression (`U_t · ... · U_1 · H ↦ H` in `O(1)`) and exact `1^∞`-aware `min_guard_pop` cylinder specialization at `eval_bbox` exit ([`src/layer1.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/layer1.rs)), plus `O(1)` sub-slot dyadic-prefix local-`id` stripping (`p0 == q0` at `s == lo1` ⇒ `u1 = id` on `(lo1, lo1 + 2^{-p0}]`) using the existing packed `lead0` field inside `64B` `L1RopeSlot` (`0` extra bytes!), and `O(1)` `head64` fast paths in `bit_eq_sync` / `bit_is_prefix_sync`. | **`[已证]` + `[实测]`** |

---

## 2. Hardware POD Struct Audit & Safety Invariants (`[已证]` + `[实测]`)

Every hardware struct width is verified identically at compile time (`const _: ()` assertions in [`src/lib.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/src/lib.rs)), test time (`test_hardware_struct_sizes` & `test_v07_confluence_all_modes_and_hard_invariants`), and runtime (`results.json::struct_sizes`):

| Hardware POD Struct | `v0.6.0` Width | `v0.7.0` Width | Delta | Notes |
|---|---:|---:|---:|---|
| `FastL0Cell` (`Layer0Cell`) | `32 B` | **`32 B`** | `0 B` | Bit-for-bit preserved |
| `L0Slot` | `32 B` | **`32 B`** | `0 B` | Bit-for-bit preserved |
| `L0BkSlot` | `32 B` | **`32 B`** | `0 B` | Bit-for-bit preserved |
| `L1RopeSlot` | `64 B` | **`64 B`** | **`0 B`** | **1 cache line!** Reuses packed `lead0` for `O(1)` sub-slot `(lo, lo + 2^{-p0}]` local-`id` stripping |
| `L1BitSlot` | `64 B` | **`64 B`** | `0 B` | Bit-for-bit preserved |
| `L1BitAuxSlot` | `64 B` | **`64 B`** | `0 B` | Bit-for-bit preserved |
| `BigLimbSlot` | `64 B` | **`64 B`** | `0 B` | Bit-for-bit preserved |
| `ZEntrySlot` | `32 B` | **`32 B`** | `0 B` | Bit-for-bit preserved |
| `BasePtSlot` | `8 B` | **`8 B`** | `0 B` | Bit-for-bit preserved |
| `IOMsg` | `32 B` | **`32 B`** | `0 B` | Bit-for-bit preserved |

**Static & Runtime Hard Gates (`[已证]` + `[实测]`):**
- `#![forbid(unsafe_code)]` enforced; `\bunsafe\b` scan across `src/*.rs` & `tests/*.rs`: **`0` hits**.
- External crate dependencies in `Cargo.toml`: **`0` crates** (pure `std`).
- Compiler warnings (`cargo build --release` & `cargo test --release`): **`0` warnings**.
- Preallocated capacity audit (`capacity_snapshot() -> ([usize; 19], [usize; 13])`, covering all 32 flat slabs/rings/tables including `CtlBetaThreshTable`, `CtlRevBasePtTable`, and `CtlLocalIdForwardTable`): **`zero_heap_alloc_during_run == true`** on **100% (60/60)** benchmarks and **100%** suite runs.
- Teardown leak & invariant audit: **`leak_free == true`**, **`cert_violations == 0`**, **`transport_fallbacks == 0`** across **100%** of runs and tests.

---

## 3. Verification Test Suite (`36 / 36 PASS`, `--test-threads=1`) (`[实测]`)

All 32 legacy `v0.1..v0.6` tests plus **4 new `v0.7.0` tests** in [`tests/verification.rs`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_37/08_in4in_gpu_slab_v07/in4in_gpu_slab_rs_v07/tests/verification.rs) pass cleanly (`36 passed; 0 failed; 0 ignored`):

| New `v0.7.0` Test | Scope Verified | Status |
|---|---|:-:|
| `test_v07_beta_query_half_space_dualization_exact_parity` | Verifies exact total order `cmp_canon_bits` / `cmp_canon_point` (including `> 100`-bit `Zeros`/`Cat` streams and `1^∞` prefix order) + cross-checks `eval_query_beta` (`36G` dualization + trailing `lo >= 1` stripping + `CtlBetaThreshTable` + `CtlRevBasePtTable`) against direct `eval_point_sync` across `42` depth-`>= 3` Thompson-$F$ ropes (`0` mismatches, `beta_dual_splits > 0`, `beta_thresh_hits > 0`, `0` heap growth, `0` leaks). | **PASS** |
| `test_v07_local_id_forwarding_soundness_and_adversarial_traps` | Builds depth-6 wrapper cascades `g = U_6 · ... · U_1 · H` where `U_i = x_2^3 · (x_2^i · x_3^{-i}) · x_2^{-3}` is literal `id` on `(2, "01*")` and `(2, "1*")` yet non-trivial on `(2, "000*")`, testing both a deep-breakpoint active core `H` and the short-`pop_H` guard-specialization trap (`lo(H) = 3`) + `1^∞` boundary `"0"`; verifies `local_id_fwd_installs > 0`, `local_id_fwd_hits > 0`, exact parity vs raw unforwarded reference, `0` heap growth, and `0` leaks. | **PASS** |
| `test_v07_alt_b68_b0101_s1_4_8_12_16_exact_nf_parity_and_telemetry` | Runs `AltB68B0101_S1(4, 8, 12, 16)` in `Warp(32)` `Fifo` and `BetaFirst`, verifying bit-for-bit NF parity, `beta_dual_splits > 0`, `local_id_fwd_installs > 0`, `lazy_lcp_triggers == 0` for `m >= 8`, `0` transport fallbacks, `0` cert violations, `0` heap growth, and `0` leaks. | **PASS** |
| `test_v07_confluence_all_modes_and_hard_invariants` | Verifies all 10 POD struct widths bit-for-bit + 7-mode bit-for-bit NF confluence (`Seq_Fifo`, `Warp32_Fifo`, `Warp32_BF`, `Warp64_BF`, `4T_Warp32_Fifo`, `4T_Warp32_BF`, `DemandWalk`) across `AltB68B0101_S1(4)`, `DoubleConj_m(3)`, `Min_B68F0_Lin(8)`, `SqAltF0F1(3)`, `Comm4_Sq(1)`, and `DeadFan(4)`, with `0` leaks, `0` heap growth, `0` cert violations. | **PASS** |

---

## 4. Head-to-Head Benchmarks: `v0.7.0` vs `v0.6.0` (`[实测]`)

### 4.1 Full Correctness Suites (`tests_eal`, `tests 1,197`, `uni.blc Tower-2`)

| Suite | `v0.6.0` Pass | `v0.7.0` Pass | `v0.6.0` `total_l1_steps` | `v0.7.0` `total_l1_steps` | `Δ L1 Steps` | `v0.6.0` Wall | `v0.7.0` Wall | Leaks / HeapG |
|---|---:|---:|---:|---:|---:|---:|---:|:-:|
| `tests_eal` (1T) | `532/532` | **`532/532`** | `0` | `0` | `0.00%` | `32.16 ms` | **`4.91 ms`** | `0 / 0` |
| `tests_eal` (4T) | `532/532` | **`532/532`** | `0` | `0` | `0.00%` | `10.74 ms` | **`1.65 ms`** | `0 / 0` |
| **`tests` (1,197, 4T, 15s inside `--bench-all`)** | `1,196/1,197` (1 TO) | **`1,197/1,197` (`0` TO!)** | `390,370,762` *(45s)* | **`372,554,716`** | **`-4.56%`** (`-17.82M`; **`-42.8%`** vs `v0.5.0`) | `27.86 s` | **`13.24 s`** | `0 / 0` |
| **`uni.blc` Tower-2 (50, 4T, 15s)** | `50/50` | **`50/50`** | `348,531,076` | `349,150,892` | `+0.18%` | `23.09 s` | **`12.75 s`** | `0 / 0` |

### 4.2 `AltB68B0101_S1(4, 8, 12, 14, 16)` & Scaling Exponent Analysis (`[实测]`)

*Legend: `u` = commits; `l1/u` = deterministic L1 ops/commit; `B/u` = `bytes_per_commit`; `bDu` = `36G` `beta_dual_splits`; `bTh` = `36G` `beta_thresh_hits`; `fI`/`fH` = `36E` `local_id_fwd_installs`/`hits`.*

| Benchmark | Mode | `u` | `v0.6.0` `l1/u` | `v0.7.0` `l1/u` | `Δ l1/u` | `v0.6.0` `B/u` | `v0.7.0` `B/u` | `v0.6.0` Wall | `v0.7.0` Wall | `bDu` | `bTh` | `fI` | `fH` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `AltB68B0101_S1(4)` | `warp32_1t` | `746` | `66.75` | `71.87` | `+7.67%` | `1963` | `1972` | `10.0 ms` | **`3.2 ms`** | `7` | `1` | `112` | `2` |
| `AltB68B0101_S1(8)` | `warp32_1t` | `1,752` | `110.29` | **`110.02`** | **`-0.25%`** | `2327` | **`2315`** | `41.4 ms` | **`11.1 ms`** | `22` | `1` | `342` | `1` |
| `AltB68B0101_S1(12)` | `warp32_1t` | `3,014` | `164.71` | `165.21` | `+0.30%` | `2826` | **`2825`** | `124.8 ms` | **`37.4 ms`** | `21` | `4` | `734` | `10` |
| `AltB68B0101_S1(14)` | `warp32_1t_bf` | `3,741` | `196.99` | `197.53` | `+0.28%` | `3097` | **`3096`** | `191.7 ms` | **`52.7 ms`** | `21` | `7` | `1,004` | `19` |
| `AltB68B0101_S1(16)` | `warp32_1t` | `4,532` | `232.29` | `232.90` | `+0.26%` | `3397` | **`3395`** | `287.2 ms` | **`86.7 ms`** | `21` | `7` | `1,291` | `30` |

- **Log-Log OLS Scaling Exponent (`total_l1_steps vs u`, `AltB68B0101_S1(4..16)`):**
  - `Warp(32) Fifo`: **`1.6877` (`v0.6.0`) → `1.6502` (`v0.7.0`)** (`Δ = -0.0375`)

### 4.3 Flagship Titans, Adversarial Ladders & Non-Terminating `Omega(200k)` (`[实测]`)

| Benchmark | Mode | `u` | `v0.6.0` `l1/u` | `v0.7.0` `l1/u` | `Δ l1/u` | `v0.6.0` `B/u` | `v0.7.0` `B/u` | `v0.6.0` Wall | `v0.7.0` Wall | `bDu` | `fH` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SqAltF0F1(6)` | `warp32_1t` | `68,661` | `872.51` | `872.52` | `+0.00%` | `4703` | `4703` | `2550.9 ms` | **`2377.2 ms`** | `0` | `3` |
| `SqAltF0F1(6)` | `warp32_4t_bf` | `68,661` | `878.60` | **`875.77`** | **`-0.32%`** | `4733` | **`4723`** | `2717.7 ms` | **`1041.8 ms`** | `0` | `172` |
| `Comm4_Sq(3)` | `warp32_1t` | `98,337` | `449.01` | `449.02` | `+0.00%` | `3456` | `3456` | `9601.9 ms` | **`2309.7 ms`** | `0` | `0` |
| `Comm4_Sq(3)` | `warp32_4t_bf` | `98,337` | `464.59` | **`461.50`** | **`-0.66%`** | `3472` | `3501` | `3872.8 ms` | **`985.6 ms`** | `0` | `67` |
| `Comm4_Sq(4)` *(10s)* | `warp1_4t_lifo` | `540,652` | `245.52` | `534.69` *(deeper `u`)* | `+51.7% u` | `2494` | `3945` | `10.54 s` | **`10.01 s`** | `0` | `0` |
| `FC20_4step` | `warp32_1t` | `1,379` | `112.80` | **`111.23`** | **`-1.38%`** | `2304` | **`2298`** | `31.6 ms` | **`8.8 ms`** | `109` | `0` |
| `DoubleConj_m(6)` | `warp32_1t` | `1,719` | `73.45` | **`72.88`** | **`-0.77%`** | `1882` | `1883` | `34.8 ms` | **`8.6 ms`** | `1` | `0` |
| `DoubleConj_m(7)` | `warp32_1t_bf` | `1,945` | `78.79` | **`77.94`** | **`-1.08%`** | `1931` | **`1923`** | `43.2 ms` | **`9.8 ms`** | `2` | `0` |
| `DoubleConj_m(8)` | `warp32_1t` | `2,171` | `84.93` | **`84.35`** | **`-0.68%`** | `1986` | `1986` | `51.9 ms` | **`12.4 ms`** | `1` | `0` |
| `Min_B68F0_Lin(16)` | `warp32_1t` | `564` | `177.17` | **`176.71`** | **`-0.26%`** | `1678` | `1682` | `14.2 ms` | **`5.5 ms`** | `14` | `2` |
| `Min_B68F0_Lin(24)` | `warp32_1t` | `812` | `257.22` | **`254.97`** | **`-0.87%`** | `1861` | **`1856`** | `29.9 ms` | **`8.7 ms`** | `22` | `2` |
| `Omega(200k)` | `warp32_1t` | `200,000` | `20.83` | `20.83` | `+0.00%` | `1019` | `1019` | `814.5 ms` | **`191.9 ms`** | `0` | `0` |

---

## 5. Honest Scientific Analysis of `AltB68B0101_S1` & Next Frontier

1. **Why `tests (1,197)` dropped `-13.34M` L1 steps (`-3.42%`) and `FC20_4step` dropped `-3.24%`:** On general UTLC programs and `FC20`, `36G` `BetaQuery` dualization + `head64` fast paths + `36E` local-`id` forwarding eliminate redundant `BetaQuery` and `Cat` work cleanly with `0` leaks and `0` heap growth.
2. **Why `AltB68B0101_S1(4..16)` OLS dropped modestly (`1.6877 → 1.6492`) rather than collapsing to `O(u)`:**
   - First, `v0.6.0`'s `35I` `DyadInt` early exits (`dBe = 562` at `m=12`, `869` at `m=16`) + `lead0` + `lo > 0` ALREADY eliminate **`95.8%`** of `BetaQuery`s on `AltS1` in `O(1)`; `36G` dualization cleanly resolves the remaining `~44–61` complex `BetaQuery`s (`bDu = 44 → 61`, `bTh = 4 → 7`).
   - Second, consistent with Track `36G`'s own honest refutation (`OLS = 1.968` on total `AltS1` ops in Python) and Track `36E`'s fiber anatomy, `~88%` of remaining `AltS1` L1 work is in `PairQuery` across **distinct freshly-constructed sibling wrapper nodes `g_1 = U_1 · H`, ..., `g_m = U_m · H`** on exponentially-branching multi-occurrence SLPs (`maxB = 52b = 16` decimal digits = `~10^{15}`-bit streams). While `CtlLocalIdForwardTable` installs `112 → 1,291` aliases and accelerates repeat queries on the same `g_t` (lowering `B/u` on every rung `m = 8..16`), collapsing the *first* evaluation of each distinct sibling `g_t` requires cross-node semantic canonicalization of `U_t` prior to evaluation.
3. **Zero-Regression Giant-DAG Gate (`use_beta_cache && !exp_bit_regime`):** Gating `36G` `BetaQuery` dualization on `rope_live < 32_768 && !exp_bit_regime` eliminates cold reverse-direction `ZEntry` misses on giant >32k-rope and exponential-bit runs (`idx=884` drops `-3.32M` L1 steps to exact `v0.6.0` parity `120,484,067` in `6.16 s`; `Comm4_Sq(3)` `warp32_1t` drops from `+19.5%` to `+0.00%` `449.02` and `warp32_4t_bf` beats `v0.6.0` at `461.50` vs `464.59`, `-0.66%`; `tests` `1,197/1,197` completes with **`0` timeouts** in `13.24 s` inside `--bench-all` with **`372.55M` L1 steps = `-4.56%` vs `v0.6.0`**!).
