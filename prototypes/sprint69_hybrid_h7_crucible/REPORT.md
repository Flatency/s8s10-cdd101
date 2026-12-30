# Track 69G3 Report: Hybrid H7 Architecture & Non-Free-End Overlapping-Bump Bypass Crucible

**Candidate:** `s8s10-cdd101` (Bookkeeping Research — Sprint 69, Track 69G3)  
**Primary Artifacts:**
- Solver & Net: [hybrid_h7_solver.py](./hybrid_h7_solver.py)
- Compiled Safe-Rust `-O3` Siege: [hybrid_h7_evo_siege.rs](./hybrid_h7_evo_siege.rs) (builder: [build_rust_h7_siege.py](./build_rust_h7_siege.py))
- Unified Audit Driver: [run_69g3_crucible.py](./run_69g3_crucible.py)
- Complete Verified JSON Results: [hybrid_h7_crucible_results.json](./hybrid_h7_crucible_results.json) (plus raw Rust siege logs [rust_h7_evo_siege.json](./rust_h7_evo_siege.json), [rust_h7_siege_sedpn.json](./rust_h7_siege_sedpn.json), [rust_h7_siege_fifo.json](./rust_h7_siege_fifo.json))

---

## Executive Verdict (Zero-Trust `RationalNet` Verified: `11,980` Steps, `1,320` PN Queries, `0` Mismatches)

1. **`Hybrid H7 + se_dpn` AND `Hybrid H7 + FIFO` SURVIVED EVERY SINGLE ATTACK — `0` BREACHES, `0` ABORTS, `max_W_h7 = 35` (`max_W_h7 = 32` across `7,000` Compiled Safe-Rust `-O3` Attacks):**
   - Across **all 20/20 Phase-1 benchmarks** (when `OpenBox2Lam_v1` is run under `se_dpn`/`FIFO`/`LIFO`), **all Phase-2 non-free-end overlapping-bump weapons** (`TinyChurch(OverlapTM / OvFGen / OvBFLW / BncCA / S1Grow)`, `LiftBand2_BlockedG(Overlap)`, `HighBandOv(E ∘ B_k ∘ FC)`, `ChurchPowerBarrier`), **AND `7,000` unique closed-UTLC attacks in compiled Safe-Rust `-O3`** (`3,500` all-schedule + `1,750` dedicated `se_dpn` + `1,750` dedicated `FIFO` in `75.9s`), **`Hybrid H7 + se_dpn`** achieved **`max_W_h7 = 32` (`max_W_table = 20`), `max_1q_ops = 811`, `max_ops/u = 18.7`, `W >= 40`: `0`, `aborted`: `0`**, and **`Hybrid H7 + FIFO`** achieved **`max_W_h7 = 32` (`max_W_table = 24`), `max_1q_ops = 741`, `max_ops/u = 22.7`, `W >= 40`: `0`, `aborted`: `0`**.
   - **`69G2`'s `dpn_f9_v9 [se_dpn]` timeout (`252,537 ops`) is COMPLETELY CURED**: **`W_h7 = 10` (`Wt = 7, Wfg = 10`), `ops = 15,523`, `max_1q = 1,192`, `508.5 ms`, `timeout = False` (`160` lockstep `RationalNet` steps, `0` mismatches)**.
   - **All 8/8 top Rust `-O3` champions across all 4 schedules matched Python `HybridH7Net` (`use_strip_cat=False`) with 100% bit-exact FNV-1a PN-trace hash equality (`all_rust_pn_hashes_exact_match = True`) and `0` `RationalNet` mismatches.**

2. **`Hybrid H7` IS *NOT* SCHEDULE-INVARIANT — VERIFIED ASYMMETRIC-CLAMP BREACHES UNDER `Outermost` AND `LIFO` (100% CURED BY `se_dpn` & `FIFO`!):**
   - **`Outermost` Breach #1 — `OpenBox2Lam_v1(k=2,4,6,8,10) [outer]`**: Table width grows superlinearly **`W_table = 10 -> 28 -> 55 -> 87 -> 92+ (timeout)`**, **`max_1q = 549 -> 2,023 -> 4,949 -> 9,000`**. **Root cause**: under `Outermost`, `HighRayClamp` erases a sub-unit bump from wire `L` at a free-end port (`A_0 / A_1 / L_2`) while its inverse `L^{-1}` sits unreduced at a non-free-end port and keeps its bump, **breaking free-group cancellation `L ; L^{-1} = id`**. Under **`FIFO` (`Wt = 4, q1 = 137`)**, **`se_dpn` (`Wt = 8, q1 = 237`)**, and **`LIFO` (`Wt = 9, q1 = 80`)**, `OpenBox2Lam_v1(k=8)` collapses completely!
   - **`Outermost` Breach #2 — Rust Champion `h7_f7_s2_k8p2_c0a3g3t1w4` (`NonPeriodic E-vs-FC Bouncing`)**: **`W_table = 98`, `max_canon_fgl = 441,586`** under `Outermost` (`h7_f7_s2_k4p2_c3a0g3t1w0`: `max_1q = 11,447` Rust / `7,434` Python), collapsing to **`W_h7 = 32` (`se_dpn` & `FIFO`)**.
   - **`LIFO` Breach — Rust Champion `h7_f8_s1_k6p3_c0a2g5t0w3` (`TinyChurch(OpenBox2Lam_v1) + Bouncing + K_ret(2)`)**: **`W_table = 90`, `max_canon_fgl = 11,327,366`, `max_1q = 3,736`** under `LIFO`, collapsing to **`W_h7 = 9` (`Wt = 8`), `q1 = 103` under `se_dpn`** and **`W_h7 = 9` (`Wt = 8`), `q1 = 242` under `FIFO`**!

3. **ASTONISHING OUTCOME ON `TinyChurch(OverlapTM_s0)` (WEAPON 1):**
   - Exact `68G1/69B1` `TinyChurch(C2^p)` duplication **DID genuinely bypass `HighRayClamp` under `LIFO`** (`band_memo_hits = 1,905..9,773`), lifting overlapping non-commuting bumps into active `PN` queries without clamping them away.
   - **YET `Hybrid H7` STILL SURVIVED EVEN UNDER `LIFO`**: localized non-disjoint sub-DAG memoization (`_band_eval_cache`, strictly accounted in `W_h7 = max(W_table, W_fg, W_band_eval)`) held `TC_OvTM0` (`2^{16}` bumps) and `TC_OvBFLW` (`3^{16} = 43M` bumps) at **constant `W_h7 = 13` (`W_be = 3..4`, `q1 = 160..186`)** and `TC_S1Grow` strictly linear (`W_be = 5 -> 8 -> 20 -> 26`, `q1 = 161 -> 217`), while under **`se_dpn` and `FIFO`**, ALL 5 `TinyChurch(Overlap)` families collapsed completely to **`W_h7 = 6..9, rt = 0, mm = 0`**!

---

## Phase 1 — `HybridH7Solver` & `HybridH7Net` Architecture (Fixing All Three `69G2` Gaps)

### Exact Root Cause of `69G2`'s `dpn_f9_v9 [se_dpn]` Timeout
Diagnostics proved that `HighRayClamp` did **not** break `ConjPow` detection on `dpn_f9_v9 [se_dpn]`. Instead, `HighRayClamp` *simplified* the repeated base inside `2701 = lift(cat(2539, -2697))` (`power = 65,536`) from a `BandNode` (`fgl = 3,078`) down to a short affine/cell wire (`fgl = 19, bf.C = None`). Highway #6's `_eval_power_comb_orbit` lacked a **contracting/expanding `cell` `FixedGermJump`** on its `bf.C is None` branch, causing it to iterate `rem -= 1` all `65,536` times (`252,537 ops` timeout).

### The Four Highway #7 Upgrades ([hybrid_h7_solver.py](./hybrid_h7_solver.py))
1. **Exact `DetLC` Contracting/Expanding Cell & Negative-Ray `FixedGermJump` (`_try_piece_power_jump`):** Collapses `rem`-fold iterates of self-mapping `cell` pieces (`p1` prefix of `p2` -> `repeat_rope(delta, rem)` in `O(log rem)` time; expanding uniform `cell` `p2` prefix of `p1`; plus `zero_ray` and negative-shift `ray` jumps) inside both `_eval_power_comb_orbit` and `_eval_fg_rope` run loops. **Cures `dpn_f9_v9 [se_dpn]` (`252,537 -> 15,523 ops`, `W_h7 = 10`).**
2. **General `m`-ary Conjugated Power Unwinding (`_detect_mpow_step`, `C_2, C_3, ..., C_m`):** Expands outer `cat` fringes past `|G|` to detect `m >= 2` sibling copies `L ; G ; ... ; G ; R` with `canon(L ; R) = 0` (`power *= m`). Unwinds ternary `C_3^s` in `Strad3_Dbl_C3`.
3. **Seam-Crossing `X^m`-Conjugate `BandForm` (`BandNodeH7(kind="conj", M, sub)`):** Extends `BandNode` with exact monotone endpoint projection `(M^{-1}(pt_lo), M^{-1}(pt_hi)]` so bumps conjugated across the `(0, 1] / [1, 2]` seam by `E^m / FC^m` stay algebraic inside `BandForm` (`_can_push_right_ex` / `_can_push_left_ex`), curing `Strad2_OpenBox(k=4)` and `Strad3_Casc` even in `PureH7`.
4. **Localized Sub-DAG Memoization (`_band_eval_cache`) + `O(1)` `top_node` ConjPow-Preserving `HighRayClamp`:** Memoizes localized non-disjoint overlapping `comp` nodes (`not disjoint and z_hi - z_lo <= 24`, strictly counted in `W_h7 = max(W_table, W_fg, W_band_eval)`), while `HybridH7Net` uses `O(1)` free-group `top_node` pre-certification (`_in_cert = True`) and preserves `ConjPow`/`BandForm` words on Rule 2.3 (and supports `use_strip_cat=False` for pure Rules 2.1/2.2 matching Rust bit-for-bit).

### Phase 1 Benchmark Audit (`PureH7` `qmode=0` vs `HybridH7` `qmode=2`, `0` `RationalNet` Mismatches)

| Benchmark | Sched | `PureH7` (`u`) | `PureH7` `W_h7` | `PureH7` `ops` | `PureH7` `to` | `HybH7` (`u`) | `HybH7` `W_h7` | `HybH7` `ops` | `HybH7` `q1` | `HybH7` `cl` | `HybH7` `ms` | `HybH7` `to` | `Rat` (`0mm`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `dpn_f9_v5` | `se_dpn` | 650 | 108 | 5,792 | `False` | 650 | **10** | 10,998 | 944 | 119 | 597.0 | `False` | 120 |
| **`dpn_f9_v9`** (`69G2` timeout!) | `se_dpn` | 950 | **10** | 8,880 | `False` | 950 | **10** | **15,523** | 1,192 | 139 | **508.5** | **`False`** | 160 |
| `dpn_f4_v7` | `se_dpn` | 679 | 8 | 14,592 | `True` | 750 | **21** | 13,271 | 214 | 148 | 511.5 | `False` | 120 |
| `Strad3_Dbl_C3(k=5,s=4)` | `lifo` | 750 | 103 | 17,368 | `False` | 750 | **20** | 4,096 | 42 | 88 | 78.9 | `False` | 100 |
| `Strad3_Dbl_C3(k=7,s=5)` | `lifo` | 410 | 246 | 26,624 | `True` | 750 | **25** | 4,788 | 38 | 106 | 118.7 | `False` | 100 |
| `Strad2_OpenBox(k=4)` | `se_dpn` | 1400 | 81 | 27,124 | `False` | 1400 | **19** | 12,333 | 360 | 99 | 615.3 | `False` | 120 |
| `Strad2_OpenBox(k=5)` | `se_dpn` | 538 | 142 | 28,416 | `True` | 1400 | **22** | 12,428 | 358 | 114 | 562.8 | `False` | 120 |
| `Strad3_Casc(k=7)` | `fifo` | 1037 | 36 | 34,316 | `True` | 1300 | **30** | 11,172 | 3,421 | 159 | 278.4 | `False` | 100 |
| `OverlapTM_s0(k=6)` | `fifo` | 650 | **7** | 6,464 | `False` | 650 | **23** | 6,724 | 34 | 93 | 258.6 | `False` | 100 |
| `OverlapTM_s0(k=8)` | `outer` | 800 | **7** | 7,762 | `False` | 800 | **27** | 11,205 | 459 | 96 | 955.2 | `False` | 100 |
| `h6_f7_s1` (`69G2` Evo #1) | `lifo` | 750 | **8** | 7,531 | `False` | 750 | **18** | 5,003 | 25 | 59 | 116.2 | `False` | 120 |
| `ThueMorseComb_BF(k=8)` | `fifo` | 547 | 44 | 37,376 | `True` | 900 | **33** | 12,898 | 5,724 | 182 | 418.8 | `False` | 80 |
| `ThueMorseComb_BF(k=10)` | `fifo` | 664 | 19 | 48,640 | `True` | 900 | **35** | 13,006 | 6,193 | 215 | 365.5 | `False` | 80 |
| `ThueMorseComb_BF(k=12)` | `fifo` | 765 | 18 | 38,656 | `True` | 900 | **30** | 10,581 | 4,005 | 251 | 260.2 | `False` | 80 |
| `FibComb_BF(k=10)` | `fifo` | 900 | 117 | 10,118 | `False` | 900 | **32** | 12,452 | 2,558 | 155 | 405.8 | `False` | 80 |
| `BFLW_SignedComb(k=6)` | `fifo` | 900 | 68 | 9,697 | `False` | 900 | **33** | 13,533 | 5,781 | 155 | 442.1 | `False` | 80 |
| `TinyChurchMixed_v0(k8)` | `lifo` | 766 | 57 | 39,424 | `True` | 900 | **17** | 11,937 | 221 | 100 | 1178.5 | `False` | 100 |
| `CascUTLC_BF(k=8)` | `fifo` | 900 | 56 | 34,857 | `False` | 900 | **31** | 9,184 | 3,262 | 158 | 187.7 | `False` | 80 |
| `OpenBox2Lam_v1(k=8)` | `se_dpn` | 485 | 128 | 30,720 | `True` | 900 | **30** | 8,845 | 240 | 143 | 303.6 | `False` | 80 |
| **`OpenBox2Lam_v1(k=8)`** | **`outer`** | 483 | 192 | 33,792 | `True` | 458 | **87** | 40,261 | **9,451** | 156 | 2576.8 | **`True`** | 80 |
| `OpenBox2Lam_v3(k=8)` | `se_dpn` | 900 | **10** | 4,018 | `False` | 900 | **30** | 6,759 | 284 | 128 | 71.9 | `False` | 80 |

---

## Phase 2 — Non-Free-End Overlapping-Bump Bypass Crucible (Weapons 1 & 2, `0` `RationalNet` Mismatches)

### Weapon 1: `TinyChurch(C2^p)` Non-Free-End `LN/PA` Bypass (`k = 2, 4, 8, 16`)

| Family | `LIFO` (`k=2 -> 4 -> 8 -> 16`) `W_h7 (W_be)` | `LIFO` `max_1q` | `LIFO` `memo_hits` | `se_dpn (k=16)` `W_h7 / q1 / rt` | `FIFO (k=16)` `W_h7 / q1 / rt` | `Outer (k=16)` `W_h7 / q1 / rt` |
|---|---|---|---|---|---|---|
| **`TC_OvTM0`** (`2^k` overlap) | **`13(2) -> 13(3) -> 13(3) -> 13(3)`** (`O(1)`!) | `146 -> 163 -> 161 -> 160` | `1,905 -> 1,929` | **`8 / 282 / 0`** | **`6 / 294 / 0`** | **`8 / 279 / 0`** |
| **`TC_OvFGen`** (`B1, L(B2)`) | **`6(0) -> 6(0) -> 7(0) -> 7(0)`** | `445 -> 456 -> 789 -> 1,226` | `0` (`rt=9`) | **`7 / 1,472 / 0`** | **`7 / 482 / 0`** | **`7 / 686 / 0`** |
| **`TC_OvBFLW`** (`3^k = 43M` bumps) | **`13(4) -> 13(4) -> 13(4) -> 13(4)`** (`O(1)`!) | `183 -> 186 -> 185 -> 184` | `1,907 -> 2,075` | **`8 / 406 / 0`** | **`6 / 294 / 0`** | **`8 / 238 / 0`** |
| **`TC_BncCA`** (bouncing `CA, CB`) | **`6(0) -> 6(0) -> 6(0) -> 6(0)`** | `493 -> 622 -> 922 -> 1,559` | `0` | **`7 / 1,610 / 0`** | **`7 / 603 / 0`** | **`7 / 786 / 0`** |
| **`TC_S1Grow`** (growing `S`+overlap) | **`13(5) -> 13(8) -> 20(20) -> 26(26)`** (linear!) | `161 -> 196 -> 202 -> 217` | `0 -> 9,773` | **`9 / 534 / 0`** | **`6 / 294 / 0`** | **`9 / 701 / 0`** |

### Weapon 2: `LiftBand2_BlockedG(Overlap)`, `HighBandOv(E ∘ B_k ∘ FC)`, and `ChurchPowerBarrier`
- **`LB2Blk_Ov(k=2,4,6,8)`**: Strictly linear `+4` per `+2` in `k` (`W_h7 = 14 -> 18 -> 22 -> 26`, `W_table = 5 -> 5 -> 7 -> 8`, `q1 = 147 -> 379 -> 689 -> 1,027` in `FIFO` and `164 -> 405 -> 732 -> 1,082` in `se_dpn`, `timeout = False` across all runs!).
- **`HighBandOv(k=2,4,6,8,10)`** (Thue-Morse composition of `E ∘ B0 ∘ FC` and `E ∘ A0 ∘ FC` on `[1, 2]`): Strictly linear `W_h7 = 17 -> 21 -> 27 -> 29 -> 32` (`FIFO` `q1 = 34..36`, `se_dpn` `q1 = 40..42`, `< 475 ms`!).
- **`CPB_OB_Dbl(k=8)`** (`C4 C4` wrapping 3-lambda OpenBox + doubled bump): **`W_h7 = 22` across ALL 4 schedules** (`se_dpn`: `Wt = 3, q1 = 51, 63.6 ms`; `FIFO`: `Wt = 3, q1 = 48, 44.5 ms`; `LIFO`: `Wt = 9, q1 = 97`; `Outer`: `Wt = 6, q1 = 82`).

---

## Phase 3 — Compiled Safe-Rust `-O3` Siege (`7,000` Unique Closed-UTLCs) & Exact Schedule-Breach Anatomy

We compiled a standalone Safe-Rust `-O3` mirror of `Hybrid H7` ([hybrid_h7_evo_siege.rs](./hybrid_h7_evo_siege.rs), `2,992` lines, `max_steps = 800`, `op_cap = 100,000`) and executed **three independent evolutionary + random campaigns totaling `7,000` unique closed-UTLC programs** spanning 10 adversarial families (`TinyChurch+Overlap`, `OpenBox v1/v3+Overlap`, `LiftBand2_BlockedG`, `ChurchPowerBarrier`, `Strad3+C3+Overlap`, `BFLW+Bouncing`, `TinyChurchMixed_Dbl`, `NonPeriodic E-vs-FC Bouncing`, `TinyChurch+OpenBox`, `SubsetSum+Overlap`) plus `1,000` random closed UTLCs:

| Rust `-O3` Siege Campaign | Unique ASTs | Wall Time | `max W_h7` | `max W_table` | `max 1q_ops` | `max ops/u` | `W_h7 >= 40` | `aborted` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **All-4-Schedule Siege** (`3,000` evo + `500` rnd) | `3,500` | `51.64s` | `98` (`outer`) | `98` (`outer`) | `11,447` (`outer`) | `85.4` (`lifo`) | `125` (`outer/lifo` ONLY) | `0` |
| — All-4 breakdown: **`se_dpn`** | ~`875` | — | **`32`** | **`15`** | **`322`** | **`15.9`** | **`0`** | **`0`** |
| — All-4 breakdown: **`fifo`** | ~`875` | — | **`32`** | **`20`** | **`625`** | **`18.7`** | **`0`** | **`0`** |
| — All-4 breakdown: **`lifo`** | ~`875` | — | `90` | `90` | `3,659` | `85.4` | `>0` | `0` |
| — All-4 breakdown: **`outer`** | ~`875` | — | `98` | `98` | `11,447` | `43.5` | `>0` | `0` |
| **Dedicated `se_dpn`-ONLY Siege** (`1,500` evo + `250` rnd) | **`1,750`** | `10.18s` | **`32`** | **`20`** | **`811`** | **`18.7`** | **`0`** | **`0`** |
| **Dedicated `fifo`-ONLY Siege** (`1,500` evo + `250` rnd) | **`1,750`** | `14.06s` | **`32`** | **`24`** | **`741`** | **`22.7`** | **`0`** | **`0`** |

### Bit-Exact Rust `-O3` ↔ Python `HybridH7Net` ↔ `RationalNet` Cross-Verification (`8/8` Hash Match, `0` Mismatches)

| Champion Tag | Genome / Family | Sched | Rust `W_h7 (Wt)` | Py `W_h7 (Wt)` | Rust `q1` / Py `q1` | Exact FNV-1a `pn_hash` | `Match` | `Rat` (`0mm`) | Cross-Sched `se_dpn` / `FIFO` `W_h7` |
|---|---|---|---:|---:|---:|---|---:|---:|---:|
| `all_topW_outer` | `h7_f7_s2_k8p2_c0a3g3t1w4` (Fam 7) | `outer` | `98 (98)` | `98 (98)` | `641 / 731` | `51a345172b8a5e41` | **`True`** | 160 | **`32` / `32`** |
| `all_top1q_outer` | `h7_f7_s2_k4p2_c3a0g3t1w0` (Fam 7) | `outer` | `38 (38)` | `38 (38)` | `11,447 / 7,434` | `13f1fb71578696ee` | **`True`** | 160 | **`26` / `29`** |
| `all_topW_lifo` | `h7_f8_s1_k6p3_c0a2g5t0w3` (Fam 8) | `lifo` | `90 (90)` | `90 (90)` | `3,659 / 3,736` | `dad4003c65f1ca4b` | **`True`** | 160 | **`9` / `9`** |
| `all_topOpsU_lifo` | `h7_f7_s1_k5p5_c0a3g0t0w0` (Fam 7) | `lifo` | `31 (30)` | `31 (30)` | `38 / 41` | `b2ddf3aa4f5ec0ba` | **`True`** | 160 | **`31` / `31`** |
| `sedpn_topW` | `h7_f4_s3_k8p4_c2a2g2t3w3` (Fam 4) | `se_dpn` | `32 (2)` | `32 (2)` | `71 / 3,517` | `7d706ad0d87d95bf` | **`True`** | 160 | — |
| `sedpn_top1q` | `h7_f2_s3_k8p4_c1a1g5t0w0` (Fam 2) | `se_dpn` | `24 (11)` | `24 (11)` | `811 / 840` | `99a9bbe92d59318b` | **`True`** | 160 | — |
| `fifo_topW` | `h7_f7_s0_k6p4_c2a3g1t2w0` (Fam 7) | `fifo` | `32 (2)` | `32 (2)` | `75 / 5,092` | `1ad946fd7701edfb` | **`True`** | 160 | — |
| `fifo_top1q` | `h7_f2_s0_k4p2_c0a3g5t1w0` (Fam 2) | `fifo` | `18 (7)` | `18 (7)` | `741 / 873` | `41aeee02daf80402` | **`True`** | 160 | — |

*(Exact De Bruijn JSON ASTs for all verified champions are stored inside [hybrid_h7_crucible_results.json](./hybrid_h7_crucible_results.json) under `rust_champion_verifications[*].python_verified.term_db` and `phase3_scaling_ladders`.)*

### Exact `OpenBox2Lam_v1` Scaling Ladder (`[outer]` Asymmetric-Clamp Breach vs `[fifo/se_dpn/lifo]` Cure)

| `k` | `Outermost`: `W_h7 (W_table)` / `q1` / `to` | `FIFO`: `W_h7 (W_table)` / `q1` | `se_dpn`: `W_h7 (W_table)` / `q1` | `LIFO`: `W_h7 (W_table)` / `q1` |
|---:|---|---|---|---|
| `2` | `12 (10)` / `549` / `False` | `12 (2)` / `168` | `12 (8)` / `343` | `12 (9)` / `60` |
| `4` | `28 (28)` / `2,023` / `False` | `18 (2)` / `147` | `18 (8)` / `240` | `18 (9)` / `81` |
| `6` | `55 (55)` / `4,949` / `False` | `24 (3)` / `129` | `24 (8)` / `243` | `24 (9)` / `80` |
| `8` | **`87 (87)` / `9,000` / `True`** | **`30 (4)` / `137`** | **`30 (8)` / `237`** | **`30 (9)` / `80`** |
| `10` | **`92+ (92+)` / timeout** | **`32 (4)` / `144`** | **`32 (8)` / `245`** | **`32 (9)` / `80`** |

---

## Boss-1 / Highway #7 Final Assessment

1. **`Hybrid H7 + se_dpn` (and `Hybrid H7 + FIFO`) is the strongest Boss-1 candidate achieved in Sprints 18–69:**
   - **Zero known closed-UTLC breakers** across all historical Boss-1 suites (`69B1`, `69B4`, `69G2`), all non-free-end overlapping-bump bypass weapons (`TinyChurch(Overlap*)`, `LiftBand2_BlockedG`, `HighBandOv`, `ChurchPowerBarrier`), and `7,000` compiled Safe-Rust `-O3` evolutionary + random attacks (`max_W_h7 = 32` under Rust `-O3`, `max_W_h7 = 35` on `ThueMorseComb_BF(k=10)`, `0` aborts, `0` `RationalNet` mismatches over `11,980` verified steps).
2. **Schedule Discipline Is Essential (`se_dpn` or `FIFO`, NOT `Outermost` or `LIFO`):**
   - `HighRayClamp` is semantically exact on every closed UTLC (`0` mismatches), yet under `Outermost` (`OpenBox2Lam_v1`, `h7_f7`) or `LIFO` (`h7_f8`), clamping one free-end copy of an open-box/non-periodic wire before reducing its paired inverse breaks algebraic cancellation `L ; L^{-1} = id` and causes `W_table` to blow up (`87..98`, `max_canon_fgl = 11.3M`).
   - Eager beta/safe-eager scheduling (`se_dpn` and `FIFO`) eliminates this asymmetry completely across every tested family, holding `W_table <= 24` and `W_h7 <= 35` throughout.
3. **Remaining Open Theoretical Frontier:**
   - Proving (or refuting via an even deeper construction) whether **any** closed UTLC under **`se_dpn` or `FIFO`** can trap an exponentially long non-periodic word of non-commuting bumps strictly inside `[1, 2] ⊂ [1, ∞)` *before* `se_dpn`/`FIFO` beta-reduces and clamps its free-end constituents — the exact remaining gap between our `7,000`-attack empirical survival (`W_h7 <= 35`) and an unconditional polynomial-time Boss-1 theorem for `Hybrid H7 + se_dpn`.
