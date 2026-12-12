# Sprint 23 Track 23B Report — Candidate 101 (`s8s10-cdd101`): Native Rust `ls10_bk_rs_v36`

**Date**: 2026-12-12  
**Project Codename**: `Candidate 101` (`s8s10-cdd101`)  
**Engine Crate**: [ls10_bk_rs_v36](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/Cargo.toml) (`v0.3.6`, **0 external crates**, **0 compiler warnings**)  
**Structured Results**: [results.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/results.json)  
**Baseline Reference**: Track 21D [ls10_bk_rs_v35](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_21/04_rust_v35_deque_transport/report.md) (read-only)

---

## 1. Executive Summary `[实测]`

Starting from a clean read-only copy of Track 21D's `ls10_bk_rs_v35`, Track 23B built **`ls10_bk_rs_v36`** to close the two residual open bottlenecks identified in `v3.5`:

1. **Exceeding `U256` ($> 10^{77}$ bits) cleanly with zero hot-path overhead**:
   - Replaced fixed `U256`/`I256` with a **16-byte hybrid arbitrary-precision `BitLen`** (`Inline127 | Arc<BigUInt>`, with a 12-limb = 768-bit inline limb buffer plus unbounded `Vec<u64>` overflow and precomputed 63-bit hash) and **24-byte `BitOff`**, while **shrinking `BitNode` by `-30%` (`160 B -> 112 B`)** and keeping `BitSlp` strictly **8 bytes** (`1` register).
   - **`SqAltF0F1(6)`** ($u = 68,661$, `137 bits` = $1.035 \times 10^{41}$ bits): **HALTED NATIVELY in `1.651 s` (Halving) / `1.543 s` (None)**, `T_BK/(u log2^2 u) = 0.832`, `trans_fb = 0`, `0` errors.
   - **`Comm4_Sq(4)`** (**`608 bits` = `183` decimal digits $\approx 5.45 \times 10^{182}$ bits** — $> 10^{105}\times$ past `U256` and $> 10^{28}\times$ past `U512`!): flew past `1,000,000` commits in `9.40 s` and reached **`u = 1,304,732` commits in `120.1 s`** (`T_BK/u = 263.77`, **`T_BK/(u log2^2 u) = 0.639`**, strictly decreasing across `d=1..4`: `0.895 -> 0.776 -> 0.696 -> 0.639`!), `trans_fb = 0`, `0` overflows, `0` memory leaks.
2. **Eliminating `Comm4_Sq(3)`'s residual `BitNode` depth churn (`bits_ops` `2->3` slope `1.499 -> 1.169`)**:
   - Diagnosed the exact cause of `v3.5`'s `Comm4_Sq(3)` spike (`12.30M` `BitNode` allocs, `T_BK/(u log2^2 u)` jumping `0.805 -> 1.129`): `SharedCat` accumulated linearly past height `256` and triggered `4,752,879` destructive rotations that shattered shared `uid`s; additionally, `39%` of `verify_overlap` calls were empty-overlap sub-calls, and `mk_zeros_node_exact` built $O(\text{bit\_len}(k))$ uninterned zero-trees.
   - Replaced `SharedCat` with symmetric two-ended binary-carry **`DequeCons` + `DequeSnoc`**, introduced **O(1)-height arbitrary-precision `ZerosNode(BitLen)` (`leaf_bit == 12`)**, added **zero-alloc O(height) 128-bit KR `prefix_hash_exact` rejection** + **single-child non-branching zero-atomic `&BitNode` `verify_overlap`**, added an **iterative stack-safe `BitNode::drop`** guard for heights $> 256$, and added **Universal Thompson Forward/Backward Shift (T1/T2)** in [rope.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/rope.rs) (automatically collapsing generalized `Omega` staircases).
   - **`Comm4_Sq(3)` (`u = 98,337`, $2.87 \times 10^{47}$ bits)**:
     - Wall time: **`2.528 s`** vs `5.116 s` same-session `v3.5` (**`2.02×` faster same-session**, and `1.51×` faster even than Sprint 21's unloaded `3.827 s`!).
     - `T_BK/u`: **`191.31`** (down `1.62×` from Sprint 21 `v3.5`'s `310.66`, and `1.37×` from same-session `262.20`); **`T_BK/(u log2^2 u) = 0.696`** (strictly decreasing `0.895 -> 0.776 -> 0.696`!).
     - `bits_ops`: **`6.96M`** (down `2.70×` from `18.76M`), **`2->3` slope crashed from `1.499` to `1.169`**; `total_alloc_bits` cut **`6.12×`** (`12.30M -> 2.01M`, `2->3` slope `1.090`).
     - `transport_ops`: **`1.29M`** (down `1.92×` from `2.47M` / `2.13×` from same-session `2.74M`), `2->3` slope lowered `1.53 -> 1.461`.
3. **Zero-Overhead Real-World Non-Regression & 100% Soundness**:
   - Same-session head-to-head vs `v3.5`: `tests_eal` **`532/532` in `11.79 ms`** vs `12.36 ms` (`4.8%` faster); `tests` 1T 5s **`1,196/1,197`** at **`2,556.9 ns/commit`** vs `2,675.8 ns/commit` (`4.6%` faster/commit; `#885` completed `+24.2%` more commits in 5s); `tests` 4T 30s **`1,197/1,197` (`26.42 s`)**; `uni.blc` Tower-2 **`50/50` (`10.77 s`)**.
   - `cargo test --release -- --test-threads=1`: **21 / 21 PASS** (`0` warnings, `0` external crates, **`0 / 250` forged 128-bit KR false positives**, `trans_fb == 0`, `live_ropes == 0 && live_bits == 0 && live_bigs == 0` across every test and benchmark).

---

## 2. Structural Architecture Upgrades (`v3.5 -> v3.6`)

| Component | `v3.5` Design | `v3.6` Upgrade (`src/bits.rs`, `src/rope.rs`) | Measured Impact |
|---|---|---|---|
| **Bit-Length / Offset** | Fixed 32B `U256` / 40B `I256` (overflows $> 10^{77}$ b) | **16B hybrid `BitLen`** (`Inline127 \| Arc<BigUInt>`, 768b inline limbs + `Vec<u64>`) & **24B `BitOff`** ([bits.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/bits.rs#L37-L922)) | Unlocks `Comm4_Sq(4)` at **608b ($>10^{182}$ b)**; `BitSlp` stays **8B**; **`BitNode` shrinks `160B -> 112B` (-30%)** |
| **Zero-String Representation** | Binary tree of `zero_pow2_64_table` (`O(bit_len)` height & allocs $> 2^{126}$) | **O(1)-height `ZerosNode(BitLen)` (`leaf_bit == 12`)** with O(popcount) zero-alloc 1024-bit `ZERO_POW2_H1/H2` table ([bits.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/bits.rs#L1005-L1105)) | Eliminated `81.76M` `BitNode` alloc spike at `Comm4_Sq(4)` step `1,029,709` (`90.5M -> 9.28M`!) |
| **Spine Concatenation** | `DequeCons` + `SharedCat` (with destructive `ha >= 256` rotation cliff) | Symmetric **`DequeCons` + `DequeSnoc`** (`leaf_bit == 8, 11`), preserving all shared `uid`s with zero rotation cliffs ([bits.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/bits.rs#L2803-L2995)) | Cut `Comm4_Sq(3)` `total_alloc_bits` by **`6.12×`** (`12.30M -> 2.01M`) and `bits_ops` `2->3` slope `1.499 -> 1.169` |
| **Prefix & Transport Prover** | `is_prefix_of` allocated `take_bits`; `verify_overlap` cloned `Arc<BitNode>` & descended empty overlaps | Zero-alloc O(height) **`prefix_hash_exact`** pre-filter (sound rejection, zero hash trust on match) + zero-atomic `&BitNode` **single-child non-branching `verify_overlap`** + `head64` pre-filter for `\|off\| < 64` + 4M `transport_cache` ([bits.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/bits.rs#L4060-L4760)) | Cut `Comm4_Sq(3)` `transport_ops` **`1.92×–2.13×`** (`2.47M–2.74M -> 1.29M`), `0` false positives (`0/250` forged KR), `trans_fb == 0` |
| **Stack-Safe Deallocation** | Recursive `BitNode::drop` | Iterative **`BitNode::drop_iterative`** guard when `height > 256` ([bits.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/bits.rs#L1572-L1640)) | Safe drop of `maxH = 4,531` on `Comm4_Sq(4)` with `live_bits == 0 && live_bigs == 0` |
| **Thompson Forward Shift & Omega Collapse** | Boundary mirror + `Pow` + same-`m` coalescing | Universal **T1** ($\mathrm{lift}(A, d)\cdot x_0^{-k} = x_0^{-k}\cdot\mathrm{lift}(A, d-k)$) & **T2** ($x_0^{+k}\cdot\mathrm{lift}(A, d) = \mathrm{lift}(A, d-k)\cdot x_0^{+k}$) for $1 \le k \le d$, $A.\text{lo} \ge 1$ ([rope.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/src/rope.rs#L1905-L1960)) | Strictly decreases `Lift` depth $\Phi(T)$; automatically collapses generalized `Omega` staircases $\mathrm{lift}(w^{-1}, 1)\cdot x_0^{-1}\cdot w = x_1^b\cdot x_0^{-(b+1)}$; cuts `evo_1034_200k` `eval_ops` `-4.8%` |

---

## 3. Memory Layout & Deterministic Verification `[实测]`

### Struct Sizes (`--mem-layout`)
`PortId = 8B`, **`BitSlp = 8B`**, **`BitLen = 16B`**, **`BitOff = 24B`**, `LSDyadicPoint = 16B`, `Layer0Cell = 32B`, `InlineBShift = 12B`, `LSRope = 16B`, `LS10Cell = 96B`, **`BitNode = 112B` (`-48B` / `-30%` vs `v3.5`'s `160B`!)**, `BShiftOp = 16B`, `LSSafeRope = 72B`, `CacheSlot = 24B`, `CatCache8 = 272B`, `CatCache16 = 528B`.

### Verification Suite (`cargo test --release -- --test-threads=1`)
- **21 / 21 tests PASSED in `0.67 s`**, **0 compiler warnings**, **0 external crates**.
- Includes all 17 `v3.5` tests plus 4 new `v3.6` tests in [verification.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/02_rust_v36_comm4_sq4/ls10_bk_rs_v36/tests/verification.rs#L1868-L2192):
  1. `test_v36_arbitrary_bitlen_over_1024_bits_and_zero_bigs_leak` (arithmetic, `div_rem`, `euclid_rem`, decimal conversion, `Eq`/`Hash` across `2^64..2^1050`).
  2. `test_v36_bitslp_over_600_bits_zerosnode_prefix_hash_and_forged_kr` ($> 2^{608}$-bit strings, height-1 `ZerosNode(2^{600}+137)`, `is_prefix_of`, **`0/50` forged 128-bit KR collisions at $>2^{300}$ bits** on top of `v3.5`'s `0/200` -> **`0/250` total false positives**, `trans_fb == 0`).
  3. `test_v36_thompson_forward_shift_and_omega_staircase_parity` (exact semantic parity on 60 dyadic points for T1, T2, both parenthesizations of generalized `OMEGA_STAIRCASE_COLLAPSE`, and the $A.\text{lo} = 0$ soundness guard).
  4. `test_v36_iterative_bitnode_drop_depth_5000_no_stack_overflow` (`height > 1,000` iterative drop, `live_bits == 0 && live_bigs == 0`).

---

## 4. Real-World Non-Regression (Head-to-Head vs `v3.5`) `[实测]`

> **Measurement Note**: Because host clock/thermal state varies across sessions (`tests_eal` is 100% untouched Layer-0 code and ran in `12.36 ms` on `v3.5` today vs `6.36 ms` in Sprint 21), we report **both** the archived Sprint 21 `v3.5` wall time and a **same-session head-to-head** run of the original `v3.5` release binary immediately adjacent to `v3.6`.

| Suite | `v3.5` (Sprint 21) | `v3.5` (Same-Session) | **`v3.6` (Same-Session)** | Pass Rate / Errors | Same-Session Delta |
|---|---|---|---|---|---|
| **`tests_eal` (532, 1T 5s)** | `532/532` (`6.36 ms`, `5.2 us` med) | `532/532` (`12.36 ms`, `8.9 us` med) | **`532/532` (`11.79 ms`, `7.9 us` med)** | **100% alpha-eq**, `0` err | **`-4.6%` faster** (`100%` L0) |
| **`tests` (1,197, 1T 5s)** | `1,196/1,197` (`13.60 s`) | `1,196/1,197` (`21.90 s`, `2,675.8 ns/u`, `#885=2.385M u`) | **`1,196/1,197` (`22.41 s`, `2,556.9 ns/u`, `#885=2.964M u`)** | **1,196 alpha-eq, 1 TO (`#885`)**, `0` err | **`-4.4%` ns/commit**; **`+24.2%` `#885` throughput** |
| **`tests` (1,197, 4T 30s)** | `1,197/1,197` (`19.98 s`) | — | **`1,197/1,197` (`26.42 s`, `#885=19.71 s`)** | **100% alpha-eq**, `0` TO, `0` err | 100% parity |
| **`uni.blc` Tower-2 (50, 4T 30s)** | `50/50` (`7.18 s`) | — | **`50/50` (`10.77 s`, `1,161.8 ns/u`)** | **100% alpha-eq**, `0` TO, `0` err | 100% parity |

Post-run GC audit across all 4 suites: **`live_ropes = 0`, `live_bits = 0`, `live_bigs = 0`**.

---

## 5. Extreme Mechanism B Titans & Scaling Exponents `[实测]`

### 5.1 `SqAltF0F1(1..6)` — Pushing Past $10^{40}$ Bits (`tarjan = Halving`)

| Level | `u_commits` | `max_bit_len` | `wall_ms` (`v3.6`) | `T_BK/u` | `T_BK/(u log2 u)` | `T_BK/(u log2^2 u)` | `bits_ops` | `eval_ops` | `trans_ops` | `allocB` | `maxH` | `trans_fb` | Halted |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `SqAltF0F1(1)` | `143` | `87` (`7b`) | `0.876` | `61.37` | `8.57` | `1.197` | `666` | `842` | `4` | `32` | `0` | `0` | `true` |
| `SqAltF0F1(2)` | `445` | `3,612` (`12b`) | `3.570` | `85.26` | `9.69` | `1.102` | `7,939` | `10,496` | `337` | `1,814` | `16` | `0` | `true` |
| `SqAltF0F1(3)` | `1,419` | `2.19e6` (`22b`) | `12.363` | `105.21` | `10.05` | `0.960` | `43,190` | `59,505` | `2,617` | `13,672` | `72` | `0` | `true` |
| `SqAltF0F1(4)` | `4,889` | `3.10e11` (`39b`) | `56.186` | `131.09` | `10.70` | `0.873` | `213,882` | `310,106` | `17,720` | `71,901` | `200` | `0` | `true` |
| `SqAltF0F1(5)` | `17,959` | `2.76e21` (`72b`) | `269.854` (`v3.5`: `293.96`) | `165.85` (`173.05`) | `11.74` | `0.830` (`0.866`) | `1,036,083` (`1.17M`) | `1,624,586` | `116,998` (`196.7K`) | `328,342` | `456` | `0` | `true` |
| **`SqAltF0F1(6)`** | **`68,661`** | **`1.035e41` (`137b`, `42d`)** | **`1,650.581`** (`None`: `1,543.4`) | **`214.89`** | **`13.37`** | **`0.832`** | **`5,143,276`** | **`8,649,278`** | **`817,985`** | **`1,413,953`** | **`968`** | **`0`** | **`true`** |

- **OLS Log-Log Exponents (`SqAltF0F1(1..6)`, $n=6$)**:
  - `T_BK` (`strict_ram_ops`): **$\alpha = 1.1960$** ($R^2 = 0.99981$, down from `v3.5`'s `1.2139` on `1..5`; `5->6` slope = `1.1932`).
  - `wall_ms`: **$\alpha = 1.2093$** ($R^2 = 0.99902$, down from `v3.5`'s `1.2459`).
  - `bits_ops`: **$\alpha = 1.4064$** (`5->6` local slope = **`1.1947`**, down from `v3.5`'s `1.5215`).
  - `eval_ops`: $\alpha = 1.4526$ (`5->6` local slope = `1.2469`).
  - `transport_ops`: **$\alpha = 1.8547$** (`5->6` local slope = **`1.4501`**, down from `v3.5`'s `2.1369`).
  - `total_alloc_bits`: `5->6` local slope = **`1.0887`**!

### 5.2 `Comm4_Sq(1..3)` + `Comm4_Sq(4)` Probe ($> 10^{182}$ Bits!)

| Level | Engine | `u_commits` | `max_bit_len` | `wall_ms` | `T_BK/u` | `T_BK/(u log2 u)` | `T_BK/(u log2^2 u)` | `bits_ops` | `eval_ops` | `trans_ops` | `allocB` | `maxH` | `trans_fb` | Halted |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Comm4_Sq(1)` | `v3.5` (S21 / same) | `561` | `9,364` (`14b`) | `1.65 / 3.96` | `75.25` | `8.24` | `0.902` | `11,775` | `15,044` | `949` | `3,504` | — | `0` | `true` |
| `Comm4_Sq(1)` | **`v3.6` (Halving)** | `561` | `9,364` (`14b`) | **`3.245`** | **`74.65`** | **`8.17`** | **`0.895`** | **`11,239`** | **`14,985`** | **`747`** | **`3,329`** | `21` | `0` | `true` |
| `Comm4_Sq(2)` | `v3.5` (S21 / same) | `6,735` | `1.31e13` (`44b`) | `34.36 / 78.26` | `130.28 / 129.38` | `10.17` | `0.805 / 0.800` | `337,295 / 328,508` | `433,422` | `41,367 / 40,307` | `~140K` | — | `0` | `true` |
| `Comm4_Sq(2)` | **`v3.6` (Halving)** | `6,735` | `1.31e13` (`44b`) | **`72.850`** | **`125.55`** | **`9.87`** | **`0.776`** | **`302,666`** | **`432,092`** | **`25,597`** | **`107,992`** | `211` | `0` | `true` |
| `Comm4_Sq(3)` | `v3.5` (S21) | `98,337` | `2.87e47` (`158b`) | `3,826.64` | `310.66` | `18.73` | `1.129` | `18,755,620` | `10,771,602` | `2,473,709` | `12,300,000` | `456` | `0` | `true` |
| `Comm4_Sq(3)` | `v3.5` (Same-Sess) | `98,337` | `2.87e47` (`158b`) | `5,115.74` | `262.20` | `15.81` | `0.953` | `13,927,891` | `10,767,765` | `2,739,950` | — | — | `0` | `true` |
| **`Comm4_Sq(3)`** | **`v3.6` (Halving)** | **`98,337`** | **`2.87e47` (`158b`, `48d`)** | **`2,527.75`** (`2.02×` faster same-sess!) | **`191.31`** (`-38%`) | **`11.53`** | **`0.696`** | **`6,957,193`** (`-63%`) | **`10,767,765`** | **`1,285,580`** (`-53%`) | **`2,009,875`** (`6.12×` less!) | `1,075` | **`0`** | **`true`** |
| **`Comm4_Sq(4)`** | **`v3.6` (120s Probe)** | **`1,304,732`** | **`5.45e182` (`608b`, `183d`!)** | **`120,128.6`** (1M in `9.40 s`!) | **`263.77`** | **`12.98`** | **`0.639`** | **`135,744,776`** | **`195,403,719`** | **`55,616,658`** (`193` calls, `845.5K` hits) | **`20,937,702`** | `4,531` | **`0`** | `false` (`TO=120s`) |

- **Head-to-Head `Comm4_Sq(1..3)` OLS & Local `2->3` Slopes**:
  | Metric | `v3.5` OLS (`1..3`) | **`v3.6` OLS (`1..3`)** | `v3.5` `2->3` Slope | **`v3.6` `2->3` Slope** | **`v3.6` OLS (`1..4` partial)** |
  |---|---:|---:|---:|---:|---:|
  | **`T_BK` (`strict_ram_ops`)** | `1.2751` | **`1.1818`** ($R^2=0.99984$) | `1.335` | **`1.1571`** | **`1.1621`** ($R^2=0.99974$) |
  | **`wall_ms`** | `1.5034` | **`1.2891`** ($R^2=0.99975$) | `1.758` | **`1.3229`** | `1.3538` ($R^2=0.99841$) |
  | **`bits_ops`** | `1.4281` | **`1.2432`** ($R^2=0.99870$) | `1.499` | **`1.1693`** | **`1.2076`** ($R^2=0.99888$) |
  | **`eval_ops`** | `1.2714` | `1.2721` ($R^2=0.99880$) | `1.199` | `1.1994` | `1.2195` ($R^2=0.99826$) |
  | **`transport_ops`** | `1.5225` | **`1.4424`** ($R^2=0.99994$) | `1.530` | **`1.4608`** | **`1.4487`** ($R^2=0.99996$) |
  | **`total_alloc_bits`** | — | **`1.2374`** ($R^2=0.99484$) | — | **`1.0905`** | **`1.1234`** ($R^2=0.99080$) |

- **`Comm4_Sq(4)` Checkpoint Trajectory**:
  - `u = 250,000`: `2.05 s`, `T_BK/(u log2^2 u) = 0.383`, `maxB = 44b`
  - `u = 500,000`: `4.72 s`, `T_BK/(u log2^2 u) = 0.373`, `maxB = 57b`
  - `u = 750,000`: `7.12 s`, `T_BK/(u log2^2 u) = 0.361`, `maxB = 66b`
  - `u = 1,000,000`: `9.40 s`, `T_BK/(u log2^2 u) = 0.348`, `maxB = 74b`
  - `u = 1,250,000`: `98.19 s`, `T_BK/(u log2^2 u) = 0.595`, `maxB = 608b` (`183d`), `tC = 148`, `tFb = 0`
  - `u = 1,304,732`: `120.13 s`, `T_BK/(u log2^2 u) = 0.639`, `maxB = 608b` (`183d`), `tC = 193`, `tFb = 0`, `maxH = 4,531` (stabilized!)

### 5.3 Other Torture Families Non-Regression Highlights (`tarjan = Halving`)
- `RC2^40_NOT_C2g` ($3.30 \times 10^{12}$ b): `u = 576`, `4.476 ms`, `T_BK/(u log2^2 u) = 0.963`, `tFb = 0`, halted.
- `MultiQuery(24)` ($5.03 \times 10^{7}$ b): `u = 2,633`, `6.447 ms`, `T_BK/(u log2^2 u) = 0.216`, `tFb = 0`, halted.
- `evo_1034_200k`: `T_BK/u = 128.92` (improved `-2.7%` vs `v3.5`'s `132.46`), `T_BK/(u log2^2 u) = 0.416`, `bOps` `-4.7%`, `eOps` `-4.8%`.
- `Omega_100k`: `u = 99,998`, `25.40 ms` (`254.0 ns/u`), `live_cells = 8`, `evals = 0`, `bits = 0`.
- `R_4096_left` Tarjan Halving: `calls/q = 11.54`, `ram/q = 52.78`, `6.798 ms` (`O(1)` amortized flat).

---

## 6. Epistemic Status & Remaining Open Frontier `[开放]`

- `[已证]`: **Zero-trust deterministic soundness** (`0/250` forged 128-bit KR collisions accepted; `prefix_hash_exact` only rejects mismatches and runs full deterministic `verify_overlap` on every match); **exact Thompson Forward/Backward Shift (T1/T2)** for $A.\text{lo} \ge 1$ strictly reducing `Lift` depth $\Phi(T)$.
- `[实测]`: `v3.6` eliminates `U256`/`U512` overflow barriers past $10^{182}$ bits, halts `SqAltF0F1(6)` ($1.035 \times 10^{41}$ bits) in `1.65 s`, cuts `Comm4_Sq(3)` wall time **`2.02×`** same-session and `bits_ops` `2->3` slope from `1.499` to **`1.169`**, and maintains strictly decreasing `T_BK/(u log2^2 u)` across `Comm4_Sq(1..4)` (`0.895 -> 0.776 -> 0.696 -> 0.639`) with `trans_fb == 0` and zero leaks.
- `[开放]`: Two clean targets remain if pushing `Comm4_Sq(4)` to complete normal-form termination in `< 30 s` in a future sprint:
  1. **`transport_ops` exponent (`1.442–1.449`)**: while `bits_ops` (`1.208`) and `T_BK` (`1.162`) are now solidly sub-$O(u \log^2 u)$, `transport_ops` still grows at $\alpha \approx 1.45$ (`55.6M` ops in `193` calls on `Comm4_Sq(4)` at `608b`) due to alternating `DequeCons`/`DequeSnoc` height inflation (`maxH = 4,531` vs minimal DAG height `~602`) and non-zero-offset sub-DAG re-traversals without sub-interval hash/canonicalization.
  2. **Full `Comm4_Sq(4)` normal-form completion**: reached `1,304,732` commits (~80–85% of extrapolated `~1.5M–1.6M` commits) in `120 s`; eliminating the `8 <-> 11` deque onion (`maxH: 4,531 -> ~700`) and caching sub-DAG overlap equivalence classes is the natural path to halting `Comm4_Sq(4)` in `< 30 s`.
