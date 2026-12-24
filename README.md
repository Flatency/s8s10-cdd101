# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.21)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses:** [Sprint 41](./docs/sprint41_6track_boss1_siege_synthesis.md) · [Sprint 42](./docs/sprint42_6track_semantic_boss1_synthesis.md) · [Sprint 52](./docs/sprint52_synthesis_zh.md) · **[Sprint 53 (6-Track Synthesis, `v4.21` 34,045-Theorem Milestone & Flagship Rust `v0.8.4`)](./docs/sprint53_synthesis_zh.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.21 — Sprint 53: **278/278 Zero-`sorry` Lean Modules / 34,045 Theorems (34,000+ Theorem Milestone!)**, Exact Tight Global Unfiltered `Full_1464` `r_K = 3 < 4 = r_+ = r_NFA` Closure, 2-Query `TopSign` Equivalence + Closed-UTLC `T_BF(k)` `1 + 2^{-2^k}` Precision Squeezing & `dup_comm` Direction-Blindness, Zero-`Classical.choice` Highway #3 `F_2 ⋊ C_2` & `RC2_Dsh1` Refutation, Zero-`Classical.choice` Operational 25-Rule `LS10 → SymDag` Bisimulation & `ddMul` Accounting, `HasFanFloor` + `ZeroCommWaveState` 1-Cocycle `DetLinearRAM`, & Upgraded Flagship Rust `in4in_gpu_slab_rs v0.8.4` (`57/57 PASS`, `FibWord(1000)` `136.26×`, `uni_tower2` 4T Sub-7.0s Record))

- **Unified 278-Module Zero-`sorry` Lean 4.24.0 Formalization — `34,045` Theorems (`formalization/lean4/`, `[机证]`)**:
  - **`278` modules / `989,509` lines / `27,960` public theorems + `6,085` private = `34,045` total theorems**, `Init`/`Std`-only (**`249` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **5 New Machine-Checked Standalone Modules in v4.21 (Sprint 53: `+28,177` lines, `+904` pub / `+81` priv = `+985` total theorems; Boss 1 & Boss 2 remain honestly open so Minor `+0.1`)**:
    - **Historic Exact Tight `r_K = 3 < 4 = r_+ = r_NFA` Closure on Entire Unfiltered `Full_1464` & Second Closed-UTLC Family `E2` (`53E`, `[机证]` + `[证伪]` + `[开放]`)**:
      - **[`UnboundedGlobalUnfilteredRankSeparation.lean`](./formalization/lean4/lean_pkg/UnboundedGlobalUnfilteredRankSeparation.lean) (`53E`, `6,539` lines, `163` pub / `48` priv = `211` theorems)**: **`[机证]` HISTORIC TIGHT CLOSURE** — proves universal `r_+(W, B) = r_NFA(W, B)` over EVERY ordered field `[OrderedFieldK K]` (`theorem_nonneg_iff_nfa`), and pure-kernel certifies an explicit 4-state `PromiseSafeNFA 4` accepting all `499/499` positive words and rejecting all `499/499` negative words on the **ENTIRE UNFILTERED 998-word `Full_1464` trace** of closed UTLC `utNestLK4D5E1`, upgrading `52E`'s inequality to exact equality **`r_K = 3 < 4 = r_+ = r_NFA`** (`theorem_Full1464_exact_rK_3_vs_rplus_rNFA_4`, refuting gap-2 on `Full_1464`). Discovers `5` brand-new global unfiltered `ω = 3 < 4 = χ` closed-UTLC families (pure-kernel proving exact `3 < 4` on `utNestLK4D5E2(1681)` `E2_alone` and `E2_sym` plus `142`-word `E2_cone` lower bounds) and proves the zero-axiom general `CausalDAG` schedule dichotomy `theorem_trifree_schedule_iff_cone_trifree`.
    - **2-Query `TopSign` Equivalence, Closed-UTLC `T_BF(k)` `1 + 2^{-2^k}` Precision Squeezing & `dup_comm` Direction-Blindness (`53D`, `[机证]` + `[证伪]` + `[开放]`)**:
      - **[`CommDirComplexityAndPrecisionBarrier.lean`](./formalization/lean4/lean_pkg/CommDirComplexityAndPrecisionBarrier.lean) (`53D`, `2,547` lines, `120` pub / `18` priv = `138` theorems)**: **`[机证]` + `[证伪]`** constructs zero-`U(F)` closed-UTLC families `T_BF(k)` / `T_NB(k)` (`astSize = 8k + 22`, `u = 11k + 14`) hitting exact `g(1) = 1 + 2^{-(2^k + k + 2)}` in BOTH Native Beta and Beta-Free (`u = 124 ⇒ 2^{-1036}`, zero-axiom `rfl`-certified `utT_BF_2`, `utT_NB_2`, and `utTM_11_16`), unconditionally refuting every `poly(n + u)`-bit fixed-point or naive binary-search evaluator. Proves the **ultimate 1-bit complexity collapse `Interface 2 ≡_P (Interface 3 + TopSign) ≡_P TopSign_{±1}`** (`2`-query `TopSign` equivalence + `min(dSepStack(g(1)), dSepStack(g⁻¹(1))) = 0` for all `g(1) ≠ 1`), and proves **10-rule `S8S10 dup_comm` direction-blindness** (`p < q` vs `p > q` is write-only on net state), sealing red-team `NP`/`PSPACE` gadgets behind exact exponential copy-tax walls.
    - **Zero-`Classical.choice` Highway #3 `F_2 ⋊ C_2` Bridge, `CompWP(F_2)` Solvers & `RC2_Dsh1` Refutation (`53C`, `[机证]` + `[证伪]` + `[实测]`)**:
      - **[`Interface2DirOracleAndCompWPBridge.lean`](./formalization/lean4/lean_pkg/Interface2DirOracleAndCompWPBridge.lean) (`53C`, `3,813` lines, `142` pub / `0` priv = `142` theorems, `23/23` core theorems `100%` ZERO `Classical.choice`!)**: **`[证伪]`** refutes naive uncompressed `d_sep ≤ poly(n + u)` on real closed UTLC (`DoubleConj(8)` reaches `589,817`; new `RC2_Dsh1(20)` hits **`1,572,866`** at `u = 319` on a non-trivial `q = 2` collision) and raw abelianized `sign(ab[1])` (`219/8,068` `COMM` errors), while empirically verifying `151` closed terms / `69,236` steps (`0` diffs, `76.17%` `COMM` decided by certified `O(1)` waterfall) and proving exponential-`d_sep` families compress to `≤ 2` RLE stack blocks (`theorem_exp_dsep_yet_O1_rle_stack`). **`[机证]`** proves faithful semidirect embedding **`W = *_o C_2 ↪ F_2 ⋊_{σ} C_2`**, linear-size `ReflDAG → F2SLP` compilation, postulate-free RLE-block `CompWP(F_2)` solvers, and Highway #3 capstone `theorem_poly_dsep_and_compwp_implies_detPolyRAM`.
    - **Zero-`Classical.choice` Operational 25-Rule `LS10 → SymDag` Bisimulation, `ddMul` Accounting & 96-Run Siege (`53B`, `[机证]` + `[证伪]` + `[实测]`)**:
      - **[`OperationalDDMulSegSLPAndSiege.lean`](./formalization/lean4/lean_pkg/OperationalDDMulSegSLPAndSiege.lean) (`53B`, `13,276` lines, `349` pub / `12` priv = `361` theorems)**: **`[证伪]`** 96 exact `LS10` siege runs break `52B`'s constant ceiling (`evo26_x2..x4` reach `dd_mul_d8 = 3, dd_superadd = 4` then plateau permanently), yet ALL `96/96` runs keep **`max(dd_mul_d18) = 0`, `max(dd_raw_superadd) = 0`, `max(dd_raw_mul_d8) = 0`** and `P_segslp = O(u)` (diagnosed as a flat single-layer RLE splice artifact). **`[机证]` (core 4 theorems strictly ZERO `Classical.choice`, `[propext, Quot.sound]`)**: compiles all 25 concrete 10-tag `LS10` active pairs directly into `SymDag` (`SegSLP` + `.affineRepeat`), proving operational bisimulation `theorem_ls10_wireHom_bisimulation`, rule-by-rule `ddMul` accounting `theorem_ls10_rules_ddMul_accounting`, and end-to-end capstone **`theorem_operational_ls10_ddMul_implies_detPolyRAM`** (`1,764/1,764` active pairs verified with `0` diffs).
    - **`HasFanFloor` + `ZeroCommWaveState` 1-Cocycle `DetLinearRAM` & Depth-1 Active-Front Anti-Deferral (`53A`, `[证伪]` + `[机证]` + `[实测]`)**:
      - **[`ZeroCommWextAndAntiDeferral.lean`](./formalization/lean4/lean_pkg/ZeroCommWextAndAntiDeferral.lean) (`53A`, `2,002` lines, `130` pub / `3` priv = `133` theorems)**: **`[证伪]`** empirically & formally refutes `0`-`COMM` `W_ext ≤ 5` and `sq_dWext = O(log u)` (`VerI_slpZ0(6,20)` hits `W_ext = 22, sq = 20` with `0` `COMM`s). **`[机证]` + `[实测]`** discovers the universal `0`-`COMM` conservation law **`HasFanFloor (1 ≤ wf(1))` + matched-wave 1-cocycle `ZeroCommWaveState`** (`0` violations across `3,291` runs), proving unconditional **`DetLinearRAM(n0 + u)`** from `[propext]` alone and unconditionally collapsing exponential-piece `slpZ0_BF(j)` (`2^{j+2} + 1` pieces) into **`O(N log N)`** RAM work, alongside the depth-`≥ 1` active-front anti-deferral dichotomy (every thunk/CPS/K-guard deferral pushes `COMM` toward `Ω(3^j)`).
  - **PR #5–#8 Cleanly Merged Under `prototypes/`**:
    - `prototypes/dynamic_bk/` (**PR #5**), `prototypes/pspace_beta/` (**PR #6**), `prototypes/fan_observability/` (**PR #7**), and `prototypes/interleaved_fronts/` (**PR #8**).
  - **Foundation from v4.2–v4.20 (Sprints 31–52, `273` modules, strengthened by PR #1–#8)**: includes Sprint 52 (`52E` historic first pure-kernel global unfiltered `Full_1464` `r_K = 3 < 4 ≤ r_+ = r_NFA`; `52D` `[P, PSPACE]` Interface-2/3 complexity sandwich & `Interface 3 + DirOracle ≤ CompWP(F_2) ∈ P`; `52B` symmetric `compSegSLP_sym` & zero-`Classical.choice` Two-Tier `ddMul` Highway #2 rescue; `52C` `JumpRope` `7`-hop `FibWord(1000)` `142.6×` & `M`-independent near-linear bridge; `52A` Dual Inversion Symmetry `K I I ≡ F_c⁻¹` & anti-deferral laws), Sprint 51 (`51A–51E`), Sprint 50 (`50A–50E` `RangeTable_DAG`, Larsen 2012 & LWY 2018 strict absorption, `∀ k` `r_K = 2k < 3k = r_+ = r_NFA`), Sprints 45–49 (`Monotone Subspace Flag`, `concreteProjectedMachine`, `OnlineGramCut_Q`, Fredman–Saks chronogram), and Sprints 31–44 (`DiamondDepth`, PR #1–#4, `SemStCAS`, Boss-2 $\Omega(u^{3/2})$ 6-tier Lower-Bound Fortress, upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27), `PAPER_A`/`PAPER_B` blueprints, zero-Mathlib Razborov `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean`).
- **Upgraded Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.8.4`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `57/57` tests PASS `[已证]`/`[实测]`)**:
  - Integrates Sprint `52C` persistent **`JumpRope` power-of-2 left-spine binary-lifting** (`JumpBlockSlab`, `BL_MAX_LEVELS = 15`, 8B atomic `LeftSpineJumpHeader`, plus L2-hot `DagJumpNode` binary-lifting cache) and Sprint `52F` **32B zero-load fast-reject `RtRecSlot` + 64-bit `RtHead::sym_mask` + `RwNode` zero-load affine pre-filter flags**, while preserving **10/10 GPU/ASIC POD struct widths bit-for-bit (`0` extra bytes)**, `BetaQuery = 0`, `0` runtime heap growth, `0` leaks, and `0` mismatches across full `audit-v084`.
  - **`JumpRope` $M$-independent $O(\log |D|)$ breakthrough**: on **`FibWord(1000)`** (`209` decimal digits, `694` bits, $M = 7.033 \times 10^{208}$), `pop_front(1)` drops from `992` naive hops to **`10` hops (`0.94 µs` vs `128.49 µs` = `136.26×` faster)** and `pop_front(Fib(500))` drops to **`6` hops (`104.10×` faster)**, staying flat under `1.0 µs` across 188 orders of magnitude with `0` leaks.
  - **First Sub-7.0s `uni_tower2` 4T Record & 4T Titan Wins**: delivers **`1,421,031` zero-load fast-rejects on `uni_tower2`** (`6,991.23 ms` 4T, **`1.050×`** faster than `v0.8.3` at **half the `RangeTable_DAG` RAM**), **`tests_eal` 1T/4T (`4.81 / 1.79 ms`, `1.080× / 1.039×`)**, **`tests` 4T (`6,245.11 ms`, `1.009×`)**, **`RC2^20` (`0.69 ms`, `1.084×`)**, **`SqAltF0F1(6)` 4T (`1.123×`) & 4T-BF (`1.070×`, `fb: 20 → 9, sc: 1 → 0`)**, **`Comm4_Sq(3)` 4T (`1.115×`) & 4T-BF (`1.073× / 1.210×` BA, `fb: 20 → 7, sc: 1 → 0`)**, and **`Comm4_Sq(4)` 4T LIFO (`1.062×` commit/s at `4.09×` lower peak bits)**, plus exact audited parity on `utDirectUA3KI3`, `TM_UA_UB(12)_KI3`, and `D(AltS1(7..8))`. See [docs/in4in_gpu_slab_rs_v084_report.md](./docs/in4in_gpu_slab_rs_v084_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.6` (`engines/in4in_cuda_v06`, Proved-Sound Compressed `RangeTable_DAG` + 64-bit `RwAff` + 16.15 KiB `__shared__` Overlay + 8B Zero-Load `RtRecSlot`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` existing POD `static_assert` unchanged, `LOCAL: 0`, preserved untouched `[实测-GPU]`)**:
  - **`BetaQuery = 0`**, **`1,133/1,133` exact BLC parity & `0` leaks**, **`3,872/3,872` inline on-GPU `RangeTable_DAG` vs `BitSlp` E5 audit (`13/13` PASS, `0` diffs)**, **`34/34` (`100.0%`) Group D benchmarks `pkZ = 0 & IO = 0 & fb = 0`**, and **`1.952×` wall / `1.869×` exact SM cycles vs `v0.4`** (**`1.836×` vs `v0.5`**, `-82.8%` L1, `SqAltF0F1(5)` `2.57×` vs `v0.5` / `-92.1%` L1, `RC2^20/40` `11.58× / 5.60×`, `DoubleConj_m(8)` `1.54×`, E2 `37.7×` vs naive unconditional `[w]X`). See [docs/in4in_cuda_v06_report.md](./docs/in4in_cuda_v06_report.md) and [engines/in4in_cuda_v06/rtx4080_v06_results.json](./engines/in4in_cuda_v06/rtx4080_v06_results.json).
- **Previous RTX 4080 CUDA `IN4IN-HW v0.5`, `v0.4` & `v0.3` Baselines (`engines/in4in_cuda_v05`, `v0.4`, `v0.3`, preserved untouched for reproducibility `[实测-GPU]`)**:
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
│   ├── in4in_cuda_v06/                        # Full-device RTX 4080 CUDA IN4IN-HW v0.6 (SM 8.9, RangeTable_DAG + 64-bit RwAff + 16.15 KiB SRAM overlay, 34/34 pkZ=0 & IO=0, 1.952× Group D; preserved untouched)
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
│       ├── lean_pkg/                          # 278 unified zero-sorry Lean 4.24.0 modules (989,509 lines, 27,960 pub / 34,045 tot)
│       ├── verify_all_278.ps1                 # Windows one-command offline verifier (249 standalone + 29 upstream bridges)
│       ├── verify_all_278.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python/Lean research prototypes (incl. PR #4–#8: alts1_finite_state, dynamic_bk, pspace_beta, fan_observability, interleaved_fronts)
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint syntheses (incl. Sprint 53 & 52) & v0.8.4 / v0.8.3 / CUDA v0.6–v0.3 engine reports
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

### 2. Verify All 278 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `249` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (249 standalone; add -UpstreamS8S10Lib <path> for all 278/278)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_278.ps1
```
```bash
# Linux / macOS (249 standalone; set S8S10_UPSTREAM_LIB=<path> for all 278/278)
bash ./formalization/lean4/verify_all_278.sh
```

### 3. Build & Run RTX 4080 CUDA `in4in_cuda_v06` (`RangeTable_DAG`, Windows + RTX 4080 / SM 8.9)
```powershell
.\engines\in4in_cuda_v06\build_and_run.ps1
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 53)

With Sprint 53 pushing the formal library past the **34,000-theorem milestone (`34,045` zero-`sorry` Lean `4.24.0` theorems across `278/278` modules, `989,509` lines — approaching 1M lines!)** while closing exact tight `r_K = 3 < 4 = r_+ = r_NFA` on the entire unfiltered 998-word `Full_1464` trace (`53E`), collapsing Interface 2/3 to 2-query `TopSign` alongside closed-UTLC `T_BF(k)` `1 + 2^{-2^k}` precision squeezing and `dup_comm` direction-blindness (`53D`), completing zero-`Classical.choice` Highway #3 `F_2 ⋊ C_2` (`53C`) and zero-`Classical.choice` 25-rule operational `LS10 → SymDag` bisimulation & `ddMul` accounting (`53B`), discovering the `HasFanFloor + ZeroCommWaveState` 1-cocycle `DetLinearRAM` law (`53A`), and shipping flagship Rust `in4in_gpu_slab_rs v0.8.4` (`57/57 PASS`, `FibWord(1000)` `136.26×`, `uni_tower2` 4T sub-7.0s record, `53F`), the remaining open frontier is narrowed to **four razor-sharp single-wall targets** across Boss 1 & Boss 2:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)` (Three Sharpened Highways)**:
   - **Highway #1 (`53A`)**: lift the `3,291`-run zero-violation `HasFanFloor + ZeroCommWaveState` 1-cocycle to a full 25-rule operational induction for unconditional **`0`-`COMM` closed-UTLC `DetLinearRAM`** (covering exponential-piece `slpZ0_BF(j)` & `VerI_slpZ0(j,k)`), then pair with depth-`≥ 1` active-front anti-deferral.
   - **Highway #2 (`53B`, zero `Classical.choice`)**: replace flat single-layer RLE splicing (`evo26_x2` jump where `max(dd_mul_d18) = 0, max(dd_raw_mul_d8) = 0`) with two-level nested `.affineRepeat` **`HierSegSLP`** and attack an unconditional operational `ddMul` bound on `LS10`.
   - **Highway #3 (`53C` + `53D`, zero `Classical.choice`)**: fuse `53D`'s 2-query `TopSign` reduction with `53C`'s `CompWP(F_2)` bridge via deterministic self-certified compressed `LCP` to eliminate linear `cmp_max_hops` on `Comm4_Sq` / `SqAlt` / `D(AltS1)`.
2. **Boss 2 — Deterministic Near-Linear Conjecture A, Single-Bit `TopSign` Red-Team & Rank Frontier (`53D` + `53E`)**:
   - On the hardness side, determine whether closed UTLC can squeeze **below `1`** to `1 - 2^{-2^{\Omega(n)}}` (exponential `d_sep_stack`) or whether multi-node `BetaFreeOpNet` single-path composition can encode `NP`/`PSPACE` into the sole surviving 1-bit bottleneck `TopSign(w)` without paying exponential copy-tax.
   - On the rank frontier (`53E`), complete `utNestLK4D5E2(1681)`'s full `950`-word tight closure, test coupled `H_7` constructions for the first global unfiltered `ω = 4 < 5 = χ` / `r_+ - r_K ≥ 2` gap-2 witness, and characterize the operational mechanism forcing `K_3` inside closed-UTLC causal cones.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
