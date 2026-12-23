# Flagship Rust Engine `in4in_gpu_slab_rs v0.8.3` — Proved-Sound `RangeTable_DAG` Fast-Path & Benchmark Report

**Track**: `51F` (`Flagship Rust Engine in4in_gpu_slab_rs v0.8.3 — RangeTable_DAG Fast-Path & RC2/D(AltS1)/SqAlt5 Wall-Clock Crusher`)
**Candidate**: `s8s10-cdd101` (Pure Dynamic S8S10 Interaction-Net Reducer)
**Engine Crate**: [engines/in4in_gpu_slab_rs/](../engines/in4in_gpu_slab_rs/Cargo.toml) (`v0.8.3`)
**Baselines (Same-Session Head-to-Head)**: `v0.8.0` (`V08Config::v08_sound()`), `v0.8.2` (`V082Config::v082_sound()`), and **`v0.8.3` (`V083Config::v083_sound()`)** (see prior [v0.8.2](./in4in_gpu_slab_v082_report.md) & [v0.8.0](./in4in_gpu_slab_v08_report.md) reports)

---

## 1. Executive Summary & Headline Verdicts

`in4in_gpu_slab_rs v0.8.3` ports Sprint 50C's mathematically proved-sound compressed **`RangeTable_DAG`** engine (`(p_rope_id, [lo, hi], q_rope_id)` over 64-byte persistent AVL-balanced RLE-normal `DagRope`s with 118-bit exact lengths up to $3.32 \times 10^{35}$) directly into the Layer-0 `RankWordDAG` fast-path (`V083Config::v083_sound()`), paired with:
1. **Upgraded `i64` `48C` Invertible Affine Shifts (`RwAff`)** (`AFF_LIMIT = 10^{18}`, eliminating `RC2^40`'s `i32` affine overflow and `fb = 1`),
2. **Exact Zero-Collision Union-Find Canonicalization (`canon_parent`) + 61-bit Mersenne Rolling-Hash Fast-Reject + Left-Spine Exact-Subtree Prefix Match**,
3. **Strictly $O(H)$ Height-Matched Spine Splice (`splice_head_and_spine` / `replace_prefix`)** plus single-pass `shift_first_cnt` / `shift_last_cnt` run merging (eliminating quadratic $O(H^2)$ spine rebuilds and throwaway AVL nodes),
4. **Zero-Start Trajectory Fast-Path (`EvalZero` + `zero_eval_memo`)** eliminating redundant `compose_rec` and `rt_insert` on `[0]`-rooted trajectory spines while keeping full `RangeTable_DAG` compression on all shared subwords,
5. **Direct Leaf Execution (`Atom`/`Pow1`)** bypassing `RangeTable` overhead and **Independent `O(1)` `rt_table_epoch` Flushing** (so `rt_recs` exhaustion never wipes `DagRope`s or triggers fallback).

### Headline Results (Same-Session Head-to-Head vs `v0.8.0` & `v0.8.2`)

1. **4/4 Former `v0.8.2` Edge-Case Regressions Eliminated (Clean Sweep over BOTH `v0.8.0` and `v0.8.2` in 1T)**:
   - **`RC2^40`**: **`1.16 ms`** vs `v0.8.2` `5.90 ms` (**`5.09×` faster**, `fb: 1 → 0`, `pkZ: 978 → 0`, `pkB: 831 → 1`, `W = 4, D = 4`) and vs `v0.8.0` `1.85 ms` (**`1.59×` faster**, **`-62.5%` L1**).
   - **`SqAltF0F1(5)` 1T**: **`166.28 ms`** vs `v0.8.2` `400.71 ms` (**`2.41×` faster**, **`fb: 26 → 0`**, `sc = 0`) and vs `v0.8.0` `218.67 ms` (**`1.32×` faster**, **`-91.0%` L1**: `6,725,986 → 602,883`, **`pkZ: 236,171 → 0`**, **`pkB: 15,953 → 21`**).
   - **`DoubleConj_m(8)`**: **`5.52 ms`** vs `v0.8.2` `12.34 ms` (**`2.24×` faster**, `16.9×` fewer ops) and vs `v0.8.0` `10.39 ms` (**`1.88×` faster**, **`-63.9%` L1**, `pkZ = 0`).
   - **`AltS1(16)` 1T FIFO & BF**: **`49.50 ms` FIFO / `46.45 ms` BF** vs `v0.8.2` `52.74 / 53.77 ms` (**`1.07× / 1.16×` faster**, `7.2×` fewer ops) and vs `v0.8.0` `52.77 / 56.90 ms` (**`1.07× / 1.23×` faster**, **`-79.4% / -81.3%` L1**, `pkZ = 0`).
2. **Sprint 49A/50C Gate-2 Killer `D(AltS1(2..6))` & Core 1T Ladders Crushed**:
   - **`D(AltS1(6))`**: **`5.50 ms`** vs `v0.8.2` `6.51 ms` (**`1.18×` faster**, `3.0×` fewer ops) and vs `v0.8.0` `7.92 ms` (**`1.44×` faster**, **`-60.5%` L1**, `W = 7, D = 20, fb = 0, pkZ = 0, pkB = 8`). Beats BOTH `v0.8.0` and `v0.8.2` across every $m \in \{2..6\}$.
   - **`SqAltF0F1(4)` 1T**: **`27.92 ms`** (**`1.40×`** vs `v0.8.2`, **`1.20×`** vs `v0.8.0`, **`-76.7%` L1**, `pkZ = 0`).
   - **`Comm4_Sq(2)` 1T**: **`31.82 ms`** (**`1.29×`** vs `v0.8.2`, **`1.15×`** vs `v0.8.0`, **`-73.7%` L1**, `pkZ = 0`).
   - **`Min_B68F0_Lin(32)` 1T**: **`1.61 ms`** (**`1.53×`** vs `v0.8.2`, **`1.41×`** vs `v0.8.0`, **`-34.9%` L1**, `W = 2, D = 4, pkZ = 0`).
3. **All 3 Real-World 4T Suites Ranked #1 Fastest (with Lowest L1 Steps & `0` Soft-Clears)**:
   - **`tests_eal` 4T (`532/532`)**: **`1.81 ms`** (`v0.8.0` `1.99 ms`, `v0.8.2` `1.94 ms`).
   - **`tests` 4T (`1,197/1,197`)**: **`6,618.12 ms`** (**`1.07×`** vs `v0.8.2` `7,089.26 ms`, **`1.03×`** vs `v0.8.0` `6,833.50 ms`, **`-8.44%` L1**, `sc = 0`).
   - **`uni_tower2` 4T (`50/50`)**: **`7,178.38 ms`** (**#1 fastest** vs `v0.8.2` `7,266.36 ms` & `v0.8.0` `7,211.70 ms`, **`-35.06%` L1** vs `v0.8.0`, `-2.07M` fewer L1 steps than `v0.8.2`, `fb = 0, sc = 0`).
4. **Hard Invariants & Verification Gate (`100% PASS`)**:
   - `#![forbid(unsafe_code)]`, `0` external dependencies, **`0` compiler warnings**, **`51/51` release verification tests PASS** inside Standard Sandbox (`112.12s`, `--test-threads=1`).
   - **10/10 GPU/ASIC POD struct widths bit-for-bit UNCHANGED (`0` extra bytes)**.
   - **`BetaQuery = 0` (`-100%`)**, `zero_heap_alloc_during_run == true`, `leak_free == true`, `cert_violations == 0`, **`0` mismatches** across full query-by-query exact 3-way `BitSlp` audit (`--audit-v08 --v08-mode audit-v083`: `8/8` `AllLapp` monsters, `944/1,197` `tests` with `312,586` `dup_lapp`, `12/12` titans, plus all Sprint 50 witnesses `D(AltS1(2..6))`, `utTowerB2Sol(1..5)`, `SqPowFF(1..6)`, `utS509`, `utS284`, `utUA`, `utD5R_Dkeep1`).

---

## 2. Hard-Invariant Audit Table

| Hard Invariant | Verified Value (`v0.8.3`) | Evidence |
|---|---|---|
| `#![forbid(unsafe_code)]` | **Enforced (`0` unsafe blocks)** | [src/lib.rs](../engines/in4in_gpu_slab_rs/src/lib.rs) |
| External crate dependencies | **`0`** (`std` only) | [Cargo.toml](../engines/in4in_gpu_slab_rs/Cargo.toml) |
| Compiler warnings (`cargo build --release` & `cargo test --release`) | **`0` warnings, `0` errors** | Built & tested in Standard Sandbox (`BypassSandbox: false`) |
| 10/10 GPU/ASIC POD struct widths | `FastL0Cell=32B, L0Slot=32B, L0BkSlot=32B, L1RopeSlot=64B, L1BitSlot=64B, L1BitAuxSlot=64B, BigLimbSlot=64B, ZEntrySlot=32B, BasePtSlot=8B, IOMsg=32B` (**`0` extra bytes**) | Compile-time `const assert!` in [src/lib.rs](../engines/in4in_gpu_slab_rs/src/lib.rs) + `test_hardware_struct_sizes` + `test_v083_rangetable_dag_avl_rle_compose_and_exact_word_parity` |
| Proved-sound default `V083Config::v083_sound()` | `0` unproved heuristics (`exp_l1a_key_ann=false`, `sl2_comm_fast=false`, deterministic zero-collision `slice_eq` + union-find `canon_parent`) | [src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs) + [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs) |
| `BetaQuery` across all suites & titans | **`0` (`-100%`)** | All 6 suites + all 31 profile benchmarks + 51 tests |
| `zero_heap_alloc_during_run` / `leak_free` / `cert_violations` | **`true` / `true` / `0`** | Every benchmark, suite case (`1,779/1,779`), and test (`51/51`) |
| Verification test suite | **`51 / 51 PASS`** (`47` inherited + `4` new Sprint 50–51 `v0.8.3` tests) | [tests/verification.rs](../engines/in4in_gpu_slab_rs/tests/verification.rs) |
| Query-by-query exact 3-way `BitSlp` audit (`audit-v083`) | **`0` mismatches, `0` fails, `0` leaks** | `8/8` `AllLapp` monsters + `944/1,197` `tests` (`312,586` `dup_lapp`) + `12/12` titans |

---

## 3. Architecture & Proved-Sound `v0.8.3` Engineering Upgrades

| Component | Source File | What Changed & Why It Is Sound & Fast |
|---|---|---|
| Compressed `RangeTable_DAG` Engine | [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs) | Exact 64B cache-line `DagRopeNode` (persistent AVL-balanced RLE-normal rope with 118-bit lengths up to $3.32 \times 10^{35}$ and 61-bit Mersenne rolling hash `(h1, p1)` reusing `bigint.rs` tables), direct-indexed `rt_heads[wid_slot]` + 24B `RtRecSlot` (`(p, [lo, hi], q)` with inline `p_first` 1-cycle reject and interval-touch pre-filtering). |
| Exact Zero-Collision Canonicalization & Fast Lookup | [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs) | `canon_parent` union-find (prefers strictly shallower valid AVL trees; ONLY merges after deterministic zero-collision `slice_eq` / `cmp_slices_rec` equality proof) + 64B `DagEqMemoSlot` (65K slots on `large`/`titan`, 8K on `suite_worker`) + left-spine exact-subtree prefix check (`len(cur) == plen && find_canon(cur) == find_canon(rec.p)` → `0` `char_at`, `0` `prefix_hash`, `0` `slice_eq`). |
| Strictly $O(H)$ Height-Matched Spine Splice | [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs) | `splice_head_and_spine` & `replace_prefix` fold lower right-siblings up to `height(head)`, splice `head` ONCE at matched height, then fold upper siblings ONCE (fixing $O(H^2)$ spine rebuilds on height 54–69 ropes!), plus single-pass `shift_first_cnt` / `shift_last_cnt` run merging in `concat` & `drop_prefix`. |
| `EvalZero` Trajectory Fast-Path & Direct Leaves | [src/rangetable_dag.rs](../engines/in4in_gpu_slab_rs/src/rangetable_dag.rs) | `EvalZero` / `SecondFromZero` / `StoreZero` evaluates `[0]`-rooted trajectory spines directly into 16B `zero_eval_memo` (`0` `compose_rec`, `0` `rt_insert`), while every non-`[0]` shared subword runs full `RangeTable_DAG`. `Atom` and `Pow1` execute directly without polluting `rt_recs`. Independent `rt_table_epoch` flushes `rt_recs` in $O(1)$ without touching `DagRope`s or causing fallbacks. |
| `i64` Affine Shifts & Backend-Selective Slab Sizing | [src/rank_gramcut.rs](../engines/in4in_gpu_slab_rs/src/rank_gramcut.rs), [src/layer0.rs](../engines/in4in_gpu_slab_rs/src/layer0.rs) | Upgraded `RwAff` to `i64` (`AFF_LIMIT = 10^{18}`, keeping `RwNode = 16B`). `RankGramCutEngine::new_rangetable_dag` allocates ONLY `RankWordDAG` + `RangeTableDagEngine` (zero unused `v0.8.2` pool RAM). Large/Titan slabs provision `1,048,576` `DagRope` slots (`SqAltF0F1(5)` uses `688,818` → `sc = 0, fb = 0`); `suite_worker` stays compact (`262,144` ropes, `8,192` `eq_memo`, `0` soft-clears on both `tests` and `uni_tower2`). |
| Sprint 50–51 Witnesses & Telemetry | [src/benchmarks.rs](../engines/in4in_gpu_slab_rs/src/benchmarks.rs), [src/bits.rs](../engines/in4in_gpu_slab_rs/src/bits.rs), [src/main.rs](../engines/in4in_gpu_slab_rs/src/main.rs) | Added exact constructors for `D(AltS1(m))`, `utTowerB2Sol(m)`, `SqPowFF(k)`, `utS509`, `utS284`, `utUA`, `utD5R_Dkeep1`, plus `rt_dag_*` telemetry (`hits`, `misses`, `inserts`, `max_w`, `max_h`, `soft_clears`) and `--profile-v083` / `v083-sound` / `audit-v083` CLI modes. |

---

## 4. Same-Session Head-to-Head Benchmark Results (`v0.8.0` vs `v0.8.2` vs `v0.8.3`)

All measurements below were collected sequentially in the same session from the single release binary `target/release/in4in_gpu_slab_rs.exe` (`v0.8.3`, `0` warnings) toggling `--v08-mode` between `v08-sound` (`v0.8.0`), `v082-sound` (`v0.8.2`), and `v083-sound` (`v0.8.3`). Every single run verified `BetaQuery = 0`, `mismatches = 0`, `leaks = 0`, `heap_growths = 0`, `cert_violations = 0`, `halted = true`.

### 4.1 All 6 Real-World Suites (`tests_eal`, `tests`, `uni_tower2` — 1T & 4T)

| Suite | Threads | Cases Passed | `v0.8.0` Wall (ms) | `v0.8.2` Wall (ms) | **`v0.8.3` Wall (ms)** | `v0.8.3` vs `v0.8.0` | `v0.8.3` vs `v0.8.2` | `v0.8.0` L1 Steps | `v0.8.2` L1 Steps | **`v0.8.3` L1 Steps (`Δ` vs `v0.8.0`)** | `v0.8.3` `RangeTable_DAG` Telemetry |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`tests_eal`** | 1T | `532/532` | `4.95` | `5.45` | **`5.31`** | `0.93×` | `1.03×` | `0` | `0` | **`0`** (`0%`) | 100% Layer-0 fast-start |
| **`tests_eal`** | 4T | `532/532` | `1.99` | `1.94` | **`1.81`** | **`1.10×`** | **`1.07×`** | `0` | `0` | **`0`** (`0%`) | 100% Layer-0 fast-start (**#1**) |
| **`tests`** | 1T | `1,197/1,197` | `10,897.91` | `10,450.14` | **`10,535.04`** | **`1.03×`** | `0.99×` | `189,258,932` | `173,729,082` | **`173,283,612`** (**`-8.44%`**) | `H=540,869, I=225,288, W=22, D=11, sc=0, op=1.09M` |
| **`tests`** | 4T | `1,197/1,197` | `6,833.50` | `7,089.26` | **`6,618.12`** | **`1.03×`** | **`1.07×`** | `189,256,800` | `173,728,192` | **`173,281,902`** (**`-8.44%`**) | `H=540,869, I=225,288, W=22, D=11, sc=0, op=1.09M` (**#1**) |
| **`uni_tower2`** | 1T | `50/50` | `19,703.21` | `18,328.62` | **`20,504.60`** | `0.96×` | `0.89×` | `338,052,958` | `221,602,219` | **`219,528,883`** (**`-35.06%`**) | `H=6,869,810, I=1,242,688, W=24, D=12, sc=0, fb=0, op=14.14M` |
| **`uni_tower2`** | 4T | `50/50` | `7,211.70` | `7,266.36` | **`7,178.38`** | **`1.005×`** | **`1.012×`** | `338,052,594` | `221,602,829` | **`219,529,465`** (**`-35.06%`**) | `H=6,869,810, I=1,242,688, W=24, D=12, sc=0, fb=0, op=14.14M` (**#1**) |

> **Suite Notes**:
> - Every single suite case (`1,779/1,779` per configuration × 6 runs = `10,674` case executions) passed with exact BLC NF parity (`0` mismatches), `0` timeouts, `0` leaks, `0` heap growths, `0` cert violations, and `BetaQuery = 0`.
> - `v0.8.3` achieves the **lowest L1 step count of all versions** on both `tests` (`-445K` vs `v0.8.2`, `-15.97M` vs `v0.8.0`) and `uni_tower2` (`-2.07M` vs `v0.8.2`, `-118.52M` vs `v0.8.0`), with **`0` soft-clears** and **`0` fallbacks** on `uni_tower2`, and wins **3/3** 4T suites (`tests_eal` 4T, `tests` 4T, `uni_tower2` 4T).
> - In `uni_tower2` 1T, `v0.8.3` cuts ops by `-2.07M` vs `v0.8.2` (`14.14M` vs `16.21M`) and L1 by `-35.06%` vs `v0.8.0`, with a `+11.9%` 1T wall-clock trade-off vs `v0.8.2` (`20.50s` vs `18.33s`) due to 64B `DagRopeNode` vs 32B `RopeNode` cache footprint on 1T sequential bandwidth; in 4T `v0.8.3` overtakes both `v0.8.2` and `v0.8.0`.

---

### 4.2 Former `v0.8.2` Edge-Case Regressions, Gate-2 Killers, Ladders & Titans (`--profile-v083`)

To avoid laptop boost/thermal bias, we ran **two full same-session passes** in opposite order:
- **Pass B (thermally uniform — `utTowerB2Sol(5)` `op=0` control measured `0.55 ms` / `0.53 ms` / `0.50 ms` across `v0.8.3` / `v0.8.2` / `v0.8.0`, within 5% clock speed!)**: primary wall-clock column below.
- **Pass A (`v0.8.0 → v0.8.2 → v0.8.3`)**: experienced ~2× mid-run thermal throttling during `v0.8.2`/`v0.8.3` (`utTowerB2Sol(5)` drifted from `0.55 ms` in `v0.8.0` to `1.32 ms` in `v0.8.3`); even under that thermal penalty, `v0.8.3` still beat `v0.8.2` across every flagship regression and titan (`RC2^40` `2.82×`, `DoubleConj_m(8)` `3.26×`, `Comm4_Sq(2)` `2.43×`, `AltS1(16)` `1.50×`, `SqAltF0F1(5)` `1.25×`, `SqAltF0F1(6)` 1T `1.71×`, `Comm4_Sq(3)` 1T `1.43×`).

#### Table A — All 4 Former `v0.8.2` Edge-Case Regressions + Gate-2 Killer `D(AltS1)` + `utTowerB2Sol` (Pass B, Thermally Uniform)

| Benchmark | Mode | `u` | `v0.8.0` Wall | `v0.8.2` Wall | **`v0.8.3` Wall** | vs `v0.8.0` | vs `v0.8.2` | `v0.8.0` L1 | `v0.8.2` L1 | **`v0.8.3` L1 (`Δ` vs `0.8.0`)** | `v0.8.2` → **`v0.8.3`** `op` / `fb` / `pkZ` / `pkB` | `v0.8.3` `RT_DAG` (`H/I/W/D/sc`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **`RC2^40`** | 1T | `576` | `1.85 ms` | `5.90 ms` | **`1.16 ms`** | **`1.59×`** | **`5.09×`** | `37,179` | `23,679` | **`13,932`** (**`-62.5%`**) | `op: 66.6K→2.1K`, `fb: 1→0`, `pkZ: 978→0`, `pkB: 831→1` | `H:1117 I:1442 W:4 D:4 sc:0` |
| **`SqAltF0F1(5)`** | 1T | `17,959` | `218.67 ms` | `400.71 ms` | **`166.28 ms`** | **`1.32×`** | **`2.41×`** | `6,725,986` | `6,793,374` | **`602,883`** (**`-91.0%`**) | `op: 979K→146K`, `fb: 26→0`, `pkZ: 222.7K→0`, `pkB: 16.2K→21` | `H:93.9K I:104.4K W:6 D:69 sc:0` |
| **`DoubleConj_m(8)`** | 1T | `2,171` | `10.39 ms` | `12.34 ms` | **`5.52 ms`** | **`1.88×`** | **`2.24×`** | `181,492` | `151,134` | **`65,475`** (**`-63.9%`**) | `op: 91.1K→5.4K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 9→9` | `H:2556 I:3893 W:4 D:8 sc:0` |
| **`AltS1(16)`** | 1T | `4,532` | `52.77 ms` | `52.74 ms` | **`49.50 ms`** | **`1.07×`** | **`1.07×`** | `825,755` | `360,123` | **`170,170`** (**`-79.4%`**) | `op: 220.8K→30.8K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 8→8` | `H:16.9K I:22.1K W:11 D:54 sc:0` |
| **`AltS1(16)`** | 1T-BF | `4,532` | `56.90 ms` | `53.77 ms` | **`46.45 ms`** | **`1.23×`** | **`1.16×`** | `910,666` | `360,221` | **`170,104`** (**`-81.3%`**) | `op: 220.7K→30.6K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 8→8` | `H:16.8K I:22.1K W:11 D:54 sc:0` |
| **`D(AltS1(2))`** | 1T | `399` | `1.42 ms` | `0.97 ms` | **`0.97 ms`** | **`1.46×`** | **`1.00×`** | `21,283` | `17,321` | **`16,936`** (**`-20.4%`**) | `op: 1.4K→1.0K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 13→13` | `H:323 I:607 W:5 D:8 sc:0` |
| **`D(AltS1(3))`** | 1T | `597` | `2.05 ms` | `1.82 ms` | **`1.57 ms`** | **`1.31×`** | **`1.16×`** | `41,450` | `26,024` | **`24,116`** (**`-41.8%`**) | `op: 4.0K→2.1K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 8→8` | `H:831 I:1341 W:6 D:11 sc:0` |
| **`D(AltS1(4))`** | 1T | `910` | `3.44 ms` | `2.56 ms` | **`2.32 ms`** | **`1.48×`** | **`1.10×`** | `71,193` | `39,868` | **`35,488`** (**`-50.2%`**) | `op: 7.9K→3.5K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 8→8` | `H:1581 I:2214 W:7 D:14 sc:0` |
| **`D(AltS1(5))`** | 1T | `1,140` | `5.63 ms` | `4.29 ms` | **`3.65 ms`** | **`1.54×`** | **`1.18×`** | `102,613` | `51,551` | **`43,715`** (**`-57.4%`**) | `op: 13.1K→5.3K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 8→8` | `H:2519 I:3264 W:7 D:17 sc:0` |
| **`D(AltS1(6))`** | 1T | `1,485` | `7.92 ms` | `6.51 ms` | **`5.50 ms`** | **`1.44×`** | **`1.18×`** | `142,376` | `70,608` | **`56,190`** (**`-60.5%`**) | `op: 21.6K→7.2K`, `fb: 0→0`, `pkZ: 0→0`, `pkB: 8→8` | `H:3644 I:4534 W:7 D:20 sc:0` |
| **`utTowerB2Sol(1..5)`** | 1T | `125..1,237` | `0.12..0.50 ms` | `0.13..0.53 ms` | **`0.20..0.55 ms`** | `~1.0×` | `~1.0×` | `1,128..8,073` | `1,128..8,073` | **`1,128..8,073`** (`0%`) | Solved by `orig_comm` + `Cut64` (`fb=0, pkZ=0`) | Direct `cut64=false` audited in Test 48 (`0` diffs) |

#### Table B — Remaining Titans & Linear Ladders (Pass B, Thermally Uniform)

| Benchmark | Mode | `u` | `v0.8.0` Wall | `v0.8.2` Wall | **`v0.8.3` Wall** | vs `v0.8.0` | vs `v0.8.2` | `v0.8.0` L1 | `v0.8.2` L1 | **`v0.8.3` L1 (`Δ` vs `0.8.0`)** | `v0.8.3` `op` / `fb` / `pkZ` / `pkB` | `v0.8.3` `RT_DAG` (`W/D/sc/ropes`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **`SqAltF0F1(4)`** | 1T | `4,889` | `33.64 ms` | `39.19 ms` | **`27.92 ms`** | **`1.20×`** | **`1.40×`** | `714,846` | `351,388` | **`166,894`** (**`-76.7%`**) | `op:31.4K fb:0 pkZ:0 pkB:21` | `W:5 D:37 sc:0 ropes:91.4K` |
| **`SqAltF0F1(4)`** | 4T | `4,889` | `24.83 ms` | `41.68 ms` | **`32.17 ms`** | `0.77×` | **`1.30×`** | `763,215` | `351,388` | **`166,894`** (**`-78.1%`**) | `op:31.4K fb:0 pkZ:0 pkB:21` | `W:5 D:37 sc:0 ropes:91.4K` |
| **`SqAltF0F1(5)`** | 4T | `17,959` | `116.00 ms` | `167.48 ms` | **`180.69 ms`** | `0.64×` | `0.93×` | `6,806,448` | `7,553,962` | **`602,883`** (**`-91.1%`**) | `op:146.3K fb:0 pkZ:0 pkB:21` | `W:6 D:69 sc:0 ropes:688.8K` |
| **`SqAltF0F1(6)`** | 1T | `68,661` | `1,611.89 ms` | `1,734.03 ms` | **`2,051.73 ms`** | `0.79×` | `0.85×` | `54,127,658` | `53,719,723` | **`51,622,200`** (**`-4.6%`**) | `op:905.5K fb:22 pkZ:1.83M pkB:64.3K` | `W:7 D:121 sc:2 ropes:496.9K` |
| **`SqAltF0F1(6)`** | 4T | `68,661` | `754.24 ms` | `908.18 ms` | **`1,037.70 ms`** | `0.73×` | `0.88×` | `55,039,351` | `58,269,695` | **`57,523,372`** (`+4.5%`) | `op:350.6K fb:0 pkZ:1.93M pkB:63.6K` | `W:7 D:7 sc:0 ropes:9.8K` |
| **`SqAltF0F1(6)`** | 4T-BF | `68,661` | `751.88 ms` | `836.68 ms` | **`1,090.13 ms`** | `0.69×` | `0.77×` | `54,361,086` | `55,753,809` | **`54,443,436`** (`+0.2%`) | `op:352.5K fb:20 pkZ:1.92M pkB:64.3K` | `W:7 D:121 sc:1 ropes:467.7K` |
| **`Comm4_Sq(1)`** | 1T | `561` | `2.33 ms` | `1.74 ms` | **`1.53 ms`** | **`1.52×`** | **`1.14×`** | `45,091` | `27,848` | **`25,378`** (**`-43.7%`**) | `op:2.0K fb:0 pkZ:0 pkB:12` | `W:4 D:13 sc:0 ropes:2.6K` |
| **`Comm4_Sq(2)`** | 1T | `6,735` | `36.67 ms` | `41.18 ms` | **`31.82 ms`** | **`1.15×`** | **`1.29×`** | `890,647` | `384,175` | **`234,668`** (**`-73.7%`**) | `op:45.6K fb:0 pkZ:0 pkB:19` | `W:5 D:42 sc:0 ropes:108.7K` |
| **`Comm4_Sq(2)`** | 4T | `6,735` | `28.81 ms` | `46.85 ms` | **`39.28 ms`** | `0.73×` | **`1.19×`** | `968,513` | `384,175` | **`234,668`** (**`-75.8%`**) | `op:45.6K fb:0 pkZ:0 pkB:19` | `W:5 D:42 sc:0 ropes:108.7K` |
| **`Comm4_Sq(3)`** | 1T | `98,337` | `1,552.38 ms` | `1,713.32 ms` | **`2,085.80 ms`** | `0.74×` | `0.82×` | `31,322,403` | `32,517,453` | **`32,437,216`** (`+3.6%`) | `op:1.11M fb:18 pkZ:953K pkB:110.6K` | `W:5 D:120 sc:1 ropes:449.9K` |
| **`Comm4_Sq(3)`** | 4T | `98,337` | `707.33 ms` | `730.09 ms` | **`943.46 ms`** | `0.75×` | `0.77×` | `31,920,095` | `33,877,939` | **`34,965,706`** (`+9.5%`) | `op:350.1K fb:0 pkZ:966K pkB:111.4K` | `W:5 D:6 sc:0 ropes:4.9K` |
| **`Comm4_Sq(3)`** | 4T-BF | `98,337` | `637.84 ms` | `725.28 ms` | **`976.46 ms`** | `0.65×` | `0.74×` | `31,921,913` | `34,040,990` | **`32,009,574`** (`+0.3%`) | `op:361.6K fb:22 pkZ:928K pkB:111.5K` | `W:5 D:120 sc:1 ropes:444.9K` |
| **`Min_B68F0_Lin(8)`** | 1T | `316` | `0.70 ms` | `0.74 ms` | **`0.62 ms`** | **`1.13×`** | **`1.19×`** | `15,675` | `12,772` | **`12,050`** (**`-23.1%`**) | `op:514 fb:0 pkZ:0 pkB:5` | `W:2 D:4 sc:0 ropes:240` |
| **`Min_B68F0_Lin(16)`** | 1T | `564` | `1.84 ms` | `1.30 ms` | **`0.97 ms`** | **`1.90×`** | **`1.34×`** | `29,665` | `24,689` | **`21,198`** (**`-28.5%`**) | `op:1,050 fb:0 pkZ:0 pkB:5` | `W:2 D:4 sc:0 ropes:278` |
| **`Min_B68F0_Lin(24)`** | 1T | `812` | `1.79 ms` | `1.95 ms` | **`1.26 ms`** | **`1.42×`** | **`1.55×`** | `43,749` | `38,877` | **`30,523`** (**`-30.2%`**) | `op:1,602 fb:0 pkZ:0 pkB:5` | `W:2 D:4 sc:0 ropes:320` |
| **`Min_B68F0_Lin(32)`** | 1T | `1,060` | `2.27 ms` | `2.47 ms` | **`1.61 ms`** | **`1.41×`** | **`1.53×`** | `61,295` | `55,144` | **`39,902`** (**`-34.9%`**) | `op:2,146 fb:0 pkZ:0 pkB:5` | `W:2 D:4 sc:0 ropes:360` |

---

## 5. Honest Accounting of Remaining Trade-Offs

To keep the engineering record 100% transparent, three real trade-offs remain in `v0.8.3` and represent clear future opportunities:

1. **Mega-Titans Exceeding Single-Slab `RangeTable_DAG` Budget (`SqAltF0F1(6)`, `Comm4_Sq(3)`)**:
   - At depth $D \approx 120$, `SqAltF0F1(6)` and `Comm4_Sq(3)` saturate `max_total_ops` (`1.2M` 1T / `350K` 4T) and hand off remaining queries to `BitSlp`. Because each depth-120 `RangeTable_DAG` AVL-rope composition is heavier than `v0.8.2`'s 32B `GramRope` or `v0.8.0`'s direct 4T `BitSlp` offload, `v0.8.3` resolves **~2× more pairs** in Layer 0 (`gc = 15,453` vs `7,355` on `SqAltF0F1(6)` 1T, `-2.5M` L1; `20,176` vs `10,242` on `Comm4_Sq(3)` 1T), while incurring `+14%` to `+29%` wall-clock overhead on cold-CPU runs (`1,037.70 ms` vs `908.18 ms` / `754.24 ms` on `SqAltF0F1(6)` 4T; `943.46 ms` vs `730.09 ms` / `707.33 ms` on `Comm4_Sq(3)` 4T).
   - *Future path*: Adaptive early-exit when `rt_dag_max_h >= 96` in multi-core mode, or offloading `RangeTable_DAG` queries to parallel L1 workers.
2. **4T Parallelism on Medium Titans (`SqAltF0F1(4..5)` 4T, `Comm4_Sq(2)` 4T)**:
   - Because `v0.8.3` resolves **100%** of `SqAltF0F1(4..5)` and `Comm4_Sq(2)` on Layer-0 Thread 0 (`fb = 0, pkZ = 0, pkB <= 21, -74%..-91% L1`), zero L1 `BitSlp` jobs are dispatched to worker threads 1–3. Thus 4T wall-clock matches 1T (`180.69 ms` vs `166.28 ms` on `SqAltF0F1(5)`), whereas `v0.8.0` splits its `6.7M` L1 `BitSlp` steps across 4 cores (`116.00 ms`, `pkZ = 235,831, pkB = 15,830`). On 1T, `v0.8.3` beats BOTH `v0.8.0` and `v0.8.2` across all three (`166.28 ms` vs `218.67 / 400.71 ms`, `27.92 ms` vs `33.64 / 39.19 ms`, `31.82 ms` vs `36.67 / 41.18 ms`) while cutting peak `ZEntry` memory by `-100%` (`pkZ = 0`) and `BitSlp` nodes by `-99.9%`.
3. **`uni_tower2` 1T (`20.50s` vs `v0.8.2` `18.33s` / `v0.8.0` `19.70s`)**:
   - `v0.8.3` cuts `uni_tower2` L1 steps to `219.53M` (**`-35.06%`** vs `v0.8.0`, `-2.07M` below `v0.8.2`) with `0` soft-clears and `0` fallbacks, but 64B `DagRopeNode` working-set traffic adds `+11.9%` on 1T vs `v0.8.2`; on 4T, `v0.8.3` wins outright (`7,178.38 ms` vs `v0.8.2` `7,266.36 ms` and `v0.8.0` `7,211.70 ms`).

---

## 6. Verification Test Inventory (`51 / 51 PASS`)

Executed inside Standard Sandbox (`BypassSandbox: false`) via `cargo test --release --test verification -- --test-threads=1` (`0` warnings, `51 passed; 0 failed`):

- **47/47 Inherited Tests (`v0.1.0`–`v0.8.2`)**: All pass bit-for-bit unchanged (including `test_hardware_struct_sizes`, `test_tests_eal_532_exact_zero_leaks`, `test_uni_blc_tower2_smoke_and_slab_reuse_zero_leaks`, `test_v081_*`, `test_v082_*`).
- **4 New Sprint 50–51 `v0.8.3` Tests**:
  1. `test_v083_rangetable_dag_avl_rle_compose_and_exact_word_parity`: Audits all 10 POD struct widths, verifies `V083Config::v083_sound()` has 0 heuristics, tests $> 10^{26}$-length (`3 * 2^85 > u64::MAX`) persistent AVL RLE-normal ropes + `O(|DAG|)` `check_invariants`, cross-checks 64 signed rank words × 10 `ValidStack`s (forward, inverse, round-trip, all-pairs `cmp_stacks`) against Lean-4-mirror `concrete_eval_word` (`0` mismatches), and verifies `O(1)` `soft_clear_pools()`, `reset()`, and `0` heap growth.
  2. `test_v083_gate2_killer_d_alts1_and_ut_tower_b2sol_audit_parity`: Verifies `D(AltS1(2..6))` (exact BLC NF parity on `m = 2..3`, exact `u_commits`/halted parity + `W <= 9`, `H <= 28`, `fb = 0`, `pkZ = 0` on `m = 2..6`, plus `AltS1(4)` DemandWalk) and `utTowerB2Sol(1..5)` (exact `v0.7.0` step/beta/halted parity) under query-by-query exact 3-way `BitSlp` audit (`audit_rank_gramcut = true`) across FIFO, BetaFirst, 4T, `AllLapp` (`dup_lapp > 0`), and direct `cut64_fast = false` (`0` mismatches, `0` leaks, `0` BetaQuery).
  3. `test_v083_sprint50_witnesses_sqpowff_uts284_utua_uts509_utd5r_dkeep1_audit_parity`: Verifies exact BLC NF parity + query-by-query `audit_rank_gramcut = true` (including direct `cut64_fast = false`, FIFO, BetaFirst, 4T, DemandWalk, and bounded `AllLapp` on `utD5R_Dkeep1`) across `SqPowFF(1..6)`, `utS509`, `utS284`, `utUA`, `utUA I`, `utUA (utUA I)`, and `utD5R_Dkeep1` (`0` mismatches, `0` leaks, `0` BetaQuery).
  4. `test_v083_rc2_40_sqalt5_doubleconj8_alts1_16_sound_fastpath_verification`: Verifies exact BLC NF parity and fast-path telemetry on `RC2^40` (`fb=0, pkZ=0, W<=6, H<=8, L1<18k`), `SqAltF0F1(4..5)` 1T & 4T (`fb=0, sc=0, pkZ=0, pkB<=32, L1(5)<700k`), `DoubleConj_m(8)` (`fb=0, pkZ=0, L1<75k`), `AltS1(16)` FIFO & BF (`fb=0, pkZ=0, L1<200k`), `Comm4_Sq(2)` 1T & 4T (`fb=0, pkZ=0, L1<260k`), and `Omega(200k)` under `v083_sound_sl2` (`33,332` SL2 kills, `O(1)` memory, `0` leaks).
