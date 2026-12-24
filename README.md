# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.22)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses:** [Sprint 41](./docs/sprint41_6track_boss1_siege_synthesis.md) · [Sprint 42](./docs/sprint42_6track_semantic_boss1_synthesis.md) · [Sprint 52](./docs/sprint52_synthesis_zh.md) · [Sprint 53](./docs/sprint53_synthesis_zh.md) · **[Sprint 54 (6-Track Synthesis, `v4.22` 1,000,000+ Line & 35,184-Theorem Milestone & RTX 4080 CUDA `v0.7`)](./docs/sprint54_synthesis_zh.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.22 — Sprint 54: **283/283 Zero-`sorry` Lean Modules / 1,026,647 Lines (1,000,000+ Line Milestone!) / 35,184 Theorems (35,000+ Theorem Milestone!)**, Unconditional Full-UTLC `oa ≠ ob ⇒ dup_comm` & `0`-`COMM` `HasFanFloorAll`, `HierSegSLP` + Zero-`Classical.choice` `ddStrahler`, Zero-Randomness `TurboDetLC` `526.8×` Crush + Zero-`Classical.choice` `TopSign ⟺ DetPolyRAM`, `0`-`COMM` `BetaFreeOpNet` Single-Wire `PSPACE`-Completeness vs Zero-Axiom `PN`-Observability Barrier, Algebraic Bifurcation `Cpl_Full_1753` `3 < 4` vs `E2_Full_1681` `4 ≤ r_K` Over Every Field, & Upgraded RTX 4080 CUDA `in4in_cuda_v07` (`1,206/1,206`, `FibWord(1000)` `105.67×`, Group D `2.236×` vs `v0.4`))

- **Unified 283-Module Zero-`sorry` Lean 4.24.0 Formalization — `1,026,647` Lines & `35,184` Theorems (`formalization/lean4/`, `[机证]`)**:
  - **`283` modules / `1,026,647` lines (1,000,000+ Line Milestone!) / `28,883` public theorems + `6,301` private = `35,184` total theorems (35,000+ Theorem Milestone!)**, `Init`/`Std`-only (**`254` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **5 New Machine-Checked Standalone Modules in v4.22 (Sprint 54: `+37,138` lines, `+923` pub / `+216` priv = `+1,139` total theorems; Boss 1 & Boss 2 remain honestly open so Minor `+0.1`)**:
    - **Unconditional Full-UTLC `oa ≠ ob ⇒ dup_comm`, `0`-`COMM` `HasFanFloorAll` & `NoWeightOpNet` (`54A`, `[证伪]` + `[机证]` + `[实测]`)**:
      - **[`FullZeroCommOperationalDetLinearRAM.lean`](./formalization/lean4/lean_pkg/FullZeroCommOperationalDetLinearRAM.lean) (`54A`, `9,071` lines, `177` pub / `45` priv = `222` theorems)**: **`[证伪]`** proves `utS509` step 1 refutes `53A`'s naive global 1-cocycle and `D(D)` step 8 shows same-origin wires can `COMM` after prior `COMM`. **`[机证]` UNCONDITIONAL FULL-UTLC THEOREMS**: by direct structural induction on `compileOpRec` and all 9 core rules, proves **all-schedule (including `COMM`) `OriginInvariant` and `O(1)` `oa ≠ ob ⇒ dup_comm`**, all-schedule `PA` strict lower bound, and universal `0`-`COMM` **`HasFanFloorAll`**; constructs the zero-weight linear-time machine `NoWeightOpNet` (`|ct| + 17u`), reducing unconditional full `0`-`COMM` `DetLinearRAM` to the single biconditional obligation **`BetaNoSelfLift`** (`0 / 3,563` empirical violations).
    - **`HierSegSLP`, Double-Large `[F, F]` Refutation & Zero-`Classical.choice` `ddStrahler` Highway #2 Rescue (`54B`, `[证伪]` + `[机证]` + `[实测]`)**:
      - **[`HierSegSLPAndDoubleLargeFFSiege.lean`](./formalization/lean4/lean_pkg/HierSegSLPAndDoubleLargeFFSiege.lean) (`54B`, `14,835` lines, `388` pub / `25` priv = `413` theorems, `20/20` core theorems `100%` ZERO `Classical.choice`!)**: **`[证伪]`** double-large `[F, F]` closed-term chains `DistinctG6_m18` drive `dd_raw_mul_d8` & `dd_mul_hier_d8` linearly to `16 > log₂ 12009` (`Level2_G2_m3` hits `minFF = 257/161`), pure-kernel refuting fixed-threshold `dd_mul = O(log u)`. **`[机证]`** two-level `HierSegSLP` arbitrary-offset splicing costs only `+4/+5` nodes (eliminating `53B`'s `evo26` artifact: `dd_superadd_c4_hier = 0` across all `96/96` runs, `D(AltS1(5))` `34.27×` compression) and rescues Highway #2 via **Strahler subadditive depth `ddStrahler(M, δ, C)`** (`max(dd_strahler_ff_d8) = 1` across `96/96` runs, wired straight to operational `LS10` `DetPolyRAM`).
    - **Zero-Randomness `TurboDetLC` `526.8×` Crush & Zero-`Classical.choice` `TopSign ⟺ DetPolyRAM` (`54C`, `[实测]` + `[机证]`)**:
      - **[`TopSignCompressedLCPHighway3.lean`](./formalization/lean4/lean_pkg/TopSignCompressedLCPHighway3.lean) (`54C`, `3,060` lines, `75` pub / `45` priv = `120` theorems, `27/27` core theorems `100%` ZERO `Classical.choice`!)**: **`[实测]`** zero-randomness, zero-hash **`TurboDetLC`** (Cole–Vishkin 6-coloring) + `JumpRope` + `TopSign` achieves `0` diffs over `70` closed terms / `47,265` steps, crushing `Comm4_Sq(2)` `cmp_max` **`11,062 → 21` (`526.8×`)**, `SqAlt(4)` **`7,822 → 26` (`300.8×`)**, and `Fib(200)` **`326,177 → 769` (`424.2×`)**, with certified `O(1)` waterfall coverage rising to **`86.39%`**. **`[机证]`** proves bit-exact compressed `LCP` & `O(H · log |D|)` bound, zero-stack-depth duality, and the Highway #3 biconditional **`poly(n + u) TopSign ⟺ DetPolyRAM(n + u)`**.
    - **`0`-`COMM` `BetaFreeOpNet` Single-Wire `PSPACE`-Completeness vs Zero-Axiom `PN`-Observability Barrier (`54D`, `[机证]` + `[开放]`)**:
      - **[`Below1SqueezeAndTopSignComplexity.lean`](./formalization/lean4/lean_pkg/Below1SqueezeAndTopSignComplexity.lean) (`54D`, `2,193` lines, `92` pub / `14` priv = `106` theorems)**: **`[机证]` PARADIGM SHIFT** — proves `0`-`COMM` closed-UTLC `BetaFreeOpNet` single wires (zero `U(F)`!) generate all of Thompson's group $F$ and single-wire `TopSign(w)` is **`PSPACE`-complete** (`T_TopSign(Φ)` encodes `TQBF` with `0` `COMM` into `7/8 < 1` vs `9/8 > 1`, `10/10` exact), ruling out any `BetaFree` single-wire polynomial solver blind to `PN` reachability / Native-Beta soundness unless `P = PSPACE`. Simultaneously proves with **ZERO axioms (`∅`)** that `UT_EXP_LAM` collapses to `id` in Native Beta and contributes strictly `0` bits to `PN` observability across every closed context, while shattering `53D`'s `d_sep_stack ≤ 4` wall (`TM11_Lams(m)` hits `m + 1 → ∞`, `W_FC_Below1(k)` hits `1 - 2^{-(2^k+1)}` on a live wire in `10k + 15` `0`-`COMM` steps).
    - **Algebraic Bifurcation on Global Unfiltered Closed-UTLC Traces: `Cpl_Full_1753` `3 < 4` vs `E2_Full_1681` `4 ≤ r_K` Over Every Field (`54E`, `[证伪]` + `[机证]` + `[开放]`)**:
      - **[`SecondFullTraceAndHigherUnfilteredSep.lean`](./formalization/lean4/lean_pkg/SecondFullTraceAndHigherUnfilteredSep.lean) (`54E`, `7,979` lines, `191` pub / `87` priv = `278` theorems)**: **`[证伪]` + `[机证]` FIRST GLOBAL UNFILTERED `ω = 3 < 4 ≤ r_K` OVER EVERY FIELD (INCL. FINITE FIELDS!)** — refutes `r_K = 3` on `E2_Full_1681` (`950` unfiltered words) via a 15-word semigroup-invertibility obstruction while proving exact `r_K = 3 < 4 = r_+ = r_NFA` & `r_K^{GL_3} ≥ 4` on `E2_cone` (`142` words). **`[机证]` SECOND INDEPENDENT FULL-TRACE TIGHT CLOSURE**: pure-kernel certifies exact **`r_K = 3 < 4 = r_+ = r_NFA`** across all 4 layers on the entire unfiltered 1,753-step trace **`Cpl_Full_1753`** (`Cpl_xL5_n4e1`, 34-cell, **`1,148` words**, only 2 words overlap with `Full_1464`), and proves (`[propext]`-only) the prefix-anchored cascade forcing `K_3` instantiated on all 4 real closed-UTLC causal cones.
  - **PR #5–#8 Cleanly Merged Under `prototypes/`**:
    - `prototypes/dynamic_bk/` (**PR #5**), `prototypes/pspace_beta/` (**PR #6**), `prototypes/fan_observability/` (**PR #7**), and `prototypes/interleaved_fronts/` (**PR #8**).
  - **Foundation from v4.2–v4.21 (Sprints 31–53, `278` modules, strengthened by PR #1–#8)**: includes Sprint 53 (`53E` exact tight global unfiltered `Full_1464` `r_K = 3 < 4 = r_+ = r_NFA` closure & universal `r_+ = r_NFA`; `53D` 2-query `TopSign` equivalence, closed-UTLC `T_BF(k)` `1 + 2^{-2^k}` precision squeezing & `dup_comm` direction-blindness; `53C` zero-`Classical.choice` Highway #3 `W = *_o C_2 ↪ F_2 ⋊ C_2`; `53B` zero-`Classical.choice` 25-rule operational `LS10 → SymDag` bisimulation; `53A` `HasFanFloor` + `ZeroCommWaveState`), Sprint 52 (`52E` first pure-kernel global unfiltered `Full_1464` separation; `52D` `[P, PSPACE]` sandwich; `52B` `compSegSLP_sym`; `52C` `JumpRope` near-linear bridge; `52A` Dual Inversion Symmetry `K I I ≡ F_c⁻¹`), Sprints 45–51 (`RangeTable_DAG`, Larsen 2012 & LWY 2018 strict absorption, `∀ k` `r_K = 2k < 3k = r_+ = r_NFA`, `OnlineGramCut_Q`, Fredman–Saks chronogram), and Sprints 31–44 (`DiamondDepth`, PR #1–#4, `SemStCAS`, Boss-2 $\Omega(u^{3/2})$ 6-tier Lower-Bound Fortress, upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27), `PAPER_A`/`PAPER_B` blueprints, zero-Mathlib Razborov `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean`).
- **Upgraded Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.7` (`engines/in4in_cuda_v07`, `JumpRope` Binary-Lifting + 64-Bit `RtHead::sym_mask` + Zero-Load Affine `RwNode`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` existing POD `static_assert` unchanged, `LOCAL: 0` across all 7 kernels `[实测-GPU]`)**:
  - **`BetaQuery = 0`**, **`1,206/1,206` exact parity & `0` leaks** (`1,133` preserved + `73` new Group E6 GPU checks), **`3,969` E1 `Cut64` + `3,872` inline on-GPU E5 `RangeTable_DAG` vs `BitSlp` audits (`0` mismatches)**, **`34/34` (`100.0%`) Group D `pkZ = 0 & IO = 0 & fb = 0`**, **`2.236×` wall / `1.933×` exact SM cycles vs `v0.4`** (flagship `SqAltF0F1(5)` **`1.056×` wall / `1.055×` cyc vs same-session `v0.6`** with `14,843` zero-load fast-rejects & `140` `DagJumpNode` jumps; E3 `15/15` wins **`1.254×`**; E4 `538/538` `tests` **`1.124×`**), and new on-GPU `JumpRope` on **`FibWord(1000)`** ($7.033 \times 10^{208}$) achieving **`78.82×` (`pop1`, `10` vs `992` hops) / `105.67×` (`popHalf`, `6` vs `500` hops)** exact `clock64()` GPU speedup with `0` leaks. See [docs/in4in_cuda_v07_report.md](./docs/in4in_cuda_v07_report.md) and [engines/in4in_cuda_v07/rtx4080_v07_results.json](./engines/in4in_cuda_v07/rtx4080_v07_results.json).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.8.4`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `57/57` tests PASS, preserved untouched `[已证]`/`[实测]`)**:
  - Integrates Sprint `52C` persistent **`JumpRope` power-of-2 left-spine binary-lifting** (`JumpBlockSlab`, `BL_MAX_LEVELS = 15`, 8B atomic `LeftSpineJumpHeader`, plus L2-hot `DagJumpNode` binary-lifting cache) and Sprint `52F` **32B zero-load fast-reject `RtRecSlot` + 64-bit `RtHead::sym_mask` + `RwNode` zero-load affine pre-filter flags**, while preserving **10/10 GPU/ASIC POD struct widths bit-for-bit (`0` extra bytes)**, `BetaQuery = 0`, `0` runtime heap growth, `0` leaks, and `0` mismatches across full `audit-v084`.
  - **`JumpRope` $M$-independent $O(\log |D|)$ breakthrough**: on **`FibWord(1000)`** (`209` decimal digits, `694` bits, $M = 7.033 \times 10^{208}$), `pop_front(1)` drops from `992` naive hops to **`10` hops (`0.94 µs` vs `128.49 µs` = `136.26×` faster)** and `pop_front(Fib(500))` drops to **`6` hops (`104.10×` faster)**, staying flat under `1.0 µs` across 188 orders of magnitude with `0` leaks.
  - **First Sub-7.0s `uni_tower2` 4T Record & 4T Titan Wins**: delivers **`1,421,031` zero-load fast-rejects on `uni_tower2`** (`6,991.23 ms` 4T, **`1.050×`** faster than `v0.8.3` at **half the `RangeTable_DAG` RAM**), **`tests_eal` 1T/4T (`4.81 / 1.79 ms`, `1.080× / 1.039×`)**, **`tests` 4T (`6,245.11 ms`, `1.009×`)**, **`RC2^20` (`0.69 ms`, `1.084×`)**, **`SqAltF0F1(6)` 4T (`1.123×`) & 4T-BF (`1.070×`, `fb: 20 → 9, sc: 1 → 0`)**, **`Comm4_Sq(3)` 4T (`1.115×`) & 4T-BF (`1.073× / 1.210×` BA, `fb: 20 → 7, sc: 1 → 0`)**, and **`Comm4_Sq(4)` 4T LIFO (`1.062×` commit/s at `4.09×` lower peak bits)**, plus exact audited parity on `utDirectUA3KI3`, `TM_UA_UB(12)_KI3`, and `D(AltS1(7..8))`. See [docs/in4in_gpu_slab_rs_v084_report.md](./docs/in4in_gpu_slab_rs_v084_report.md).
- **Previous RTX 4080 CUDA `IN4IN-HW v0.6`, `v0.5`, `v0.4` & `v0.3` Baselines (`engines/in4in_cuda_v06`, `v0.5`, `v0.4`, `v0.3`, preserved untouched for reproducibility `[实测-GPU]`)**:
  - `v0.6` (`RangeTable_DAG` + 64-bit `RwAff` + 16.15 KiB SRAM overlay, `34/34` `pkZ = 0 & IO = 0`, `1.952×` Group D vs `v0.4`, `1,133/1,133` parity, `3,872/3,872` E5 audit): [docs/in4in_cuda_v06_report.md](./docs/in4in_cuda_v06_report.md) and [engines/in4in_cuda_v06/rtx4080_v06_results.json](./engines/in4in_cuda_v06/rtx4080_v06_results.json).
  - `v0.5` (`GramCut_Q` + $O(1)$ `RwAff`, `31/34` `pkZ = 0`, `1.20×–1.67×` vs `v0.4`, `3,529/3,529` E5 audit): [docs/in4in_cuda_v05_report.md](./docs/in4in_cuda_v05_report.md).
  - `v0.4` (beta-free `CoalescedO1` + `FreeRack` + `Cut64`, `BetaQuery = 0`, `1,115/1,115` parity, `Min_B68F0_Lin(32)` `5.07×`): [docs/in4in_cuda_v04_report.md](./docs/in4in_cuda_v04_report.md).
  - `v0.3` (baseline batched `Omega(65,536×1,000)` `1.758 GIPS` / `788.1 GB/s`, `532/532` `tests_eal`, `34/34` Group D): [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md).
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`, `[实测]`/`[已证]`)**:
  - `6/6` `.spv` binaries verified under `spirv-val --target-env vulkan1.3`, live RTX 4080 Vulkan **`1.8004 GIPS`** on batched `Omega(16k×1k)`, plus 5-module (`1,672`-line) IEEE 1800-2017 SystemVerilog RTL + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/jump-blocks/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(2..4)` & `SqAlt(5..6)` | `DoubleConj_m(8)` & `RC2^20/40` | `AltS1(14..16)` & `D(AltS1(6..8))` | `JumpRope` / `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.8.4 sound`, `0 unsafe`, `bQ=0`, `57/57`)** | **`0` L1 allocs** (`532/532`, **`4.81 ms` 1T / `1.79 ms` 4T #1**, `1.080×`/`1.039×`) | **`1,197/1,197`** (**`6.25 s` #1**, `1.009×` vs `v0.8.3`, **`173.3M` L1**, `399.7K` `fR`, `sc=0`) | **`50 / 50`** (**`6.99 s` #1 sub-7.0s record**, **`1.050×`**, `1.42M` `fR`, `fb=0, sc=0`, half RAM) | `SqAlt(6)` 4T: **`1,029 ms` (`1.123×`)**, 4T-BF: **`1,013 ms` (`1.070×`)**; `C4(3)` 4T: **`811–814 ms` (`1.115×`)**; `C4(4)` 4T: **`235k u/s` (`1.062×`, `4.09×` lower `pkB`)** | `DC(8)`: **`5.55 ms` (`pkZ=0`)**; `RC2^20`: **`0.69 ms` (`1.084×`)**; `RC2^40`: **`1.17 ms` (`fb=0, pkZ=0`)** | `AltS1(16)` BA: **`47.54 ms` (`1.062×`, `pkZ=0`)**; `D(AltS1(6))`: **`5.75 ms`**, `D(AltS1(8))`: **`12.06 ms` (`fb=0, pkZ=0`)** | `FibWord(1000)`: **`10` hops (`136.26×`, `0.94 µs`)**; `Omega`: **`0` leaks** (`O(1)` RAM) |
| **RTX 4080 CUDA `in4in_cuda_v07` (`SM 8.9`, `JumpRope` + `sym_mask`, `bQ=0`)** | **`65k` nets `8.01 ms`** (`6.16 ms` P0; `532/532`, `100%` coal) | **`538/538` real `tests`** (**`2.15 s`**, **`1.124×`** vs `v0.6_ss`, `bQ=0`, `IO -34.8%`, `pkZ -55.6%`) | `Tower1(I/K_I/C2C2)`: **`bQ=0, IO=0, pkZ=0`** (`1.28–1.35×` vs `v0.6_ss`) | `SqAlt(5)`: **`8.80 s` (`2.77×` vs `v0.4`, `1.056×` vs `v0.6_ss`, `14.8k` `fR`, `140` `dag_lj`, `pkZ=0`)**; `C4(2)`: **`2.11 s` (`1.64×`, `5.9k` `fR`, `pkZ=0`)** | `DC(8)`: **`464.5 ms` (`1.59×` vs `v0.4`, `pkZ=0`)**; `RC2^40`: **`82.7 ms` (`3.26×`, `pkZ=0, fb=0`)** | `AltS1(14)`: **`1.45 s` (`2.20×` vs `v0.4`, `pkZ=0`)**; `D(AltS1(6))`: **`255.3 ms` (`2.07×`, `pkZ=0`)** | `FibWord(1000)`: **`10`/`6` hops (`78.82×`/`105.67×` GPU)**; `65k×1k`: **`1.671 GIPS` P0** (`34/34` `pkZ=0`, **`2.236×`** Group D) |
| **RTX 4080 CUDA `in4in_cuda_v06` (`SM 8.9`, `RangeTable_DAG`, `bQ=0`)** | **`65k` nets `7.24 ms`** (`532/532`, `100%` coal) | **`538/538` real `tests`** (`2.33 s`, `0.952×` cyc, `bQ=0`, `IO -41.3%`, `pkZ -53.8%`) | `Tower1(I/K_I/C2C2)`: **`bQ=0, IO=0, pkZ=0`** (`0.95×` cyc) | `SqAlt(5)`: **`10.39 s` (`2.34×`/`2.57×`, `-92.1%` L1, `pkZ=0, fb=0`)**; `C4(2)`: **`2.13 s` (`1.62×`, `-79.8%` L1, `pkZ=0`)** | `DC(8)`: **`479.7 ms` (`1.54×`, `-43.1%` L1, `pkZ=0`; uncond `37.7×`)**; `RC2^40`: **`89.5 ms` (`3.01×`/`5.60×`, `pkZ=0, fb=0`)** | `AltS1(14)`: **`1.66 s` (`2.06×`, `-81.2%` L1, `pkZ=0`)**; `D(AltS1(6))`: **`286.7 ms` (`2.09×`, `-64.9%` L1, `pkZ=0`)** | `65k×1k`: **`1.345 GIPS` / `602.8 GB/s`** (**`34/34` `pkZ=0 & IO=0`**; `33`-net **`1.952×`**) |
| **RTX 4080 CUDA `in4in_cuda_v05` (`SM 8.9`, `GramCut_Q`, `bQ=0`)** | **`65k` nets `7.51 ms`** (`532/532`, `100%` coal) | **`538/538` real `tests`** (`2.13 s`, `bQ=0`, `IO -42.6%`, `pkZ -56.0%`) | `Tower1(I/K_I/C2C2)`: **`bQ=0, IO=0, pkZ=0`** | `C4(3)-10k`: **`957.1 ms`** (`1.40×`/`1.69×`, `pkZ=0, IO=0`); `C4(2)`: **`2.22 s`** (`-57.9%` L1, `pkZ=0`) | `DC(8)`: **`670.7 ms`** (`pkZ=0, IO=0`; uncond `[w]X` `4.30×`) | `AltS1(10..14)`: **`1.41×–1.67×`** vs `v0.4` (`2.25×–2.32×` vs `v0.3`, `pkZ=0, IO=0`) | `16k×1k`: **`1.302 GIPS` / `583.5 GB/s`** (`31/34` `pkZ=0`) |
| **RTX 4080 CUDA `in4in_cuda_v04` (`SM 8.9`, beta-free, `bQ=0`)** | **`65k` nets `6.98 ms`** (`532/532`, `100%` coal) | **`538/538` real `tests`** (`1.92 s`, `bQ=0`, `IO -85.9%`) | `Tower1(I/K_I/C2C2)`: **`bQ=0, IO=0, ZE -96.8%`** | `C4(3)-10k`: **`1.40 s`** (`1.15×`, `Bits -89.6%`) | `DC(8)`: **`544.3 ms`** (`CoalescedO1` prevents `31.67×` blowup, `0` leaks) | `AltS1(14)`: **`2.58 s`** (`1.47×`, `bQ=0`; `MinB68(32)`: **`5.07×`**) | `16k×1k`: **`1.308 GIPS` / `586.2 GB/s`** (`100k`: `IO=0`) |
| **RTX 4080 CUDA `in4in_cuda_v03` (`SM 8.9`, baseline)** | **`65k` nets `5.92 ms`** (`532/532`, `100%` coal) | — | — | `C4(3)-10k`: **`1.65 s`** (`IO -86%`) | `DC(8)`: **`461.2 ms`** (100% on-GPU, `0` leaks) | `AltS1(12)`: **`2.15 s`** (100% on-GPU) | `65k×1k`: **`1.758 GIPS` / `788.1 GB/s`** (`100k`: `IO=0`) |
| **RTX 4080 Vulkan 1.3 SPIR-V (`in4in_vulkan_spirv_rtl`)** | — | — | — | — | — | — | `16k×1k`: **`1.8004 GIPS`** (`0` leaks) |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.3.8`)** | `5.9` / `2.3 ms` | `1,197/1,197` (`9.60 s`) | `50 / 50` (`9.93 s`) | `C4(3)`: `3.65 s` (1T) | — | — | `100k`: `16.97 ms` (`0` leaks) |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `10 ms` (`67.8%` unary) | `1,196` (`68.8%` unary) | — | **TIMEOUT** | **TIMEOUT** | **TIMEOUT** | `12` (`0` unary) |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.8.4 (57/57 tests, BetaQuery=0, JumpRope binary-lifting + 32B zero-load RtRecSlot + 64-bit sym_mask + RangeTable_DAG, 0 deps)
│   ├── in4in_cuda_v07/                        # Upgraded full-device RTX 4080 CUDA IN4IN-HW v0.7 (SM 8.9, JumpRope binary-lifting + 64-bit RtHead::sym_mask + zero-load affine RwNode, 1,206/1,206 parity, FibWord(1000) 105.67×, 34/34 pkZ=0 & IO=0, 2.236× Group D vs v0.4)
│   ├── in4in_cuda_v06/                        # Earlier full-device RTX 4080 CUDA IN4IN-HW v0.6 (RangeTable_DAG baseline, preserved untouched for reproducibility)
│   ├── in4in_cuda_v05/                        # Earlier full-device RTX 4080 CUDA IN4IN-HW v0.5 (GramCut_Q baseline, preserved untouched for reproducibility)
│   ├── in4in_cuda_v04/                        # Earlier full-device beta-free RTX 4080 CUDA IN4IN-HW v0.4 baseline (preserved untouched for reproducibility)
│   ├── in4in_cuda_v03/                        # Earlier full-device RTX 4080 CUDA IN4IN-HW v0.3 baseline (preserved untouched for reproducibility)
│   ├── in4in_cuda_v02/                        # Earlier RTX 4080 CUDA IN4IN-HW v0.2 baseline (1.596 GIPS)
│   ├── in4in_vulkan_spirv_rtl/                # Portable Vulkan 1.3 SPIR-V shaders + IEEE 1800-2017 SystemVerilog RTL + cycle sim
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.8 (Rope-Cert + RepMod + Deque, 26/26 tests)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 283 unified zero-sorry Lean 4.24.0 modules (1,026,647 lines, 28,883 pub / 35,184 tot)
│       ├── verify_all_283.ps1                 # Windows one-command offline verifier (254 standalone + 29 upstream bridges)
│       ├── verify_all_283.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python/Lean research prototypes (incl. PR #4–#8: alts1_finite_state, dynamic_bk, pspace_beta, fan_observability, interleaved_fronts)
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint syntheses (incl. Sprint 54, 53 & 52) & v0.8.4 / v0.8.3 / CUDA v0.7–v0.3 engine reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.8.4 (57/57 tests, BetaQuery=0, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release --test verification -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 283 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `254` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (254 standalone; add -UpstreamS8S10Lib <path> for all 283/283)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_283.ps1
```
```bash
# Linux / macOS (254 standalone; set S8S10_UPSTREAM_LIB=<path> for all 283/283)
bash ./formalization/lean4/verify_all_283.sh
```

### 3. Build & Run RTX 4080 CUDA `in4in_cuda_v07` (`JumpRope` + `RtHead::sym_mask` + `RangeTable_DAG`, Windows + RTX 4080 / SM 8.9)
```powershell
.\engines\in4in_cuda_v07\build_and_run.ps1
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 54)

With Sprint 54 crossing BOTH the **1,000,000-line zero-`sorry` Lean `4.24.0` milestone (`1,026,647` lines across `283/283` modules)** and the **35,000-theorem milestone (`35,184` zero-`sorry` theorems)** — proving unconditional all-schedule full-UTLC `OriginInvariant` & `O(1)` `oa ≠ ob ⇒ dup_comm` plus `0`-`COMM` `HasFanFloorAll` (`54A`), rescuing Highway #2 with `HierSegSLP` & zero-`Classical.choice` `ddStrahler` (`54B`), achieving `526.8×` zero-randomness `TurboDetLC` & zero-`Classical.choice` `TopSign ⟺ DetPolyRAM` (`54C`), exposing `0`-`COMM` `BetaFreeOpNet` single-wire `PSPACE`-completeness vs the zero-axiom `PN`-observability barrier (`54D`), proving the algebraic bifurcation between `Cpl_Full_1753` (`1,148`w exact `3 < 4`) and `E2_Full_1681` (`950`w `ω = 3 < 4 ≤ r_K` over every field, `54E`), and shipping RTX 4080 CUDA `in4in_cuda_v07` (`1,206/1,206` parity, `FibWord(1000)` `105.67×`, Group D `2.236×` vs `v0.4`, `54F`) — the remaining open frontier pivots cleanly onto five decisive Sprint 55 walls:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)` (Three Sharpened Highways)**:
   - **Highway #1 (`54A → 55A`)**: close the single remaining biconditional obligation **`BetaNoSelfLift`** (`0/3,563` empirical violations) via box-nesting / acyclicity induction to prove unconditional **`0`-`COMM` closed-UTLC `DetLinearRAM`**.
   - **Highway #2 (`54B → 55B`, zero `Classical.choice`)**: stress-test `dd_strahler_ff_d8 = 1` with balanced binary-tree & shared-DAG sieges and unify `[F, F]`-quotiented `ddStrahler` on operational `LS10` (`O(1) ⇒ DetPolyRAM`, `O(log N) ⇒ DetQuasiPolyRAM`).
   - **Highway #3 (`54C → 55C`, zero `Classical.choice`)**: formalize deterministic Cole–Vishkin 6-coloring locally consistent parsing (`L = 1, R = 5`) in Lean `4.24.0` for `O(polylog)` compressed `LCP` over misaligned `CAT` trees, and measure Native-Beta `TopSign` complexity.
2. **Boss 2 — Native-Beta `TopSign` Red-Team & Global Unfiltered Rank Frontier (`54D` + `54E`)**:
   - **Native-Beta Red-Team (`54D → 55D`)**: once the Beta-Free ghost `F_c⁻¹` is eliminated by the zero-axiom `PN`-observability barrier, test whether Native Beta (`RationalNet`) with `COMM ≥ 1` can synthesize `F_c⁻¹`/`x_1` without exponential copy-tax to make Native-Beta single-wire `TopSign` `PSPACE`-complete, or push live `PN` collisions to `d_sep_stack = ω(u)`.
   - **Rank Frontier (`54E → 55E`)**: complete `E2_Full_1681`'s explicit `4×4` WFA + 4-state NFA for exact **`ω = 3 < 4 = r_K = r_+ = r_NFA`**, audit the 3 newly discovered coupled families, and target parametric all-`m` global unfiltered separation and `ω = 4 < 5 = χ`.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
