# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.23)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses:** [Sprint 42](./docs/sprint42_6track_semantic_boss1_synthesis.md) · [Sprint 52](./docs/sprint52_synthesis_zh.md) · [Sprint 53](./docs/sprint53_synthesis_zh.md) · [Sprint 54](./docs/sprint54_synthesis_zh.md) · **[Sprint 55 (6-Track Synthesis, `v4.23` 36,510-Theorem Record & Flagship Rust `v0.8.5`)](./docs/sprint55_synthesis_zh.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.23 — Sprint 55: **288/288 Zero-`sorry` Lean Modules / 1,070,029 Lines / 36,510 Theorems (+43,382 Lines & +1,326 Theorems Single-Sprint Record!)**, Unconditional `Origin-FastReject` & `0`-`COMM` `FanPtOneUnique` + `ctOmega` Sharpness Refutation, Sound Two-Tier Strahler Trichotomy & `SharedNestCant` `max(stTT - d_ov) = 3`, First Standalone Lean Zero-`Classical.choice` Cole–Vishkin 6-Coloring `TurboDetLC` + `98.86%` `O(1)` Coverage, `0`-`COMM` Native-Beta Single-Wire `TopSign` `PSPACE`-Completeness & `0`-Axiom NB↔BF Mirror Duality, Exact `ω = 3 < 4 = r_K = r_+ = r_NFA` Across All 3 `end_idx = 2` Families + Universal `∀ m` Parametric Separation, & Upgraded Flagship Rust `in4in_gpu_slab_rs v0.8.5` (`63/63 PASS`, `12.88M` Audited `0` Mismatches, `18/23` AB+BA Wins, `TurboDetLC` `27,433.9×`))

- **Unified 288-Module Zero-`sorry` Lean 4.24.0 Formalization — `1,070,029` Lines & `36,510` Theorems (`formalization/lean4/`, `[机证]`)**:
  - **`288` modules / `1,070,029` lines / `29,905` public theorems + `6,605` private = `36,510` total theorems**, `Init`/`Std`-only (**`259` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` external imports).
  - **5 New Machine-Checked Standalone Modules in v4.23 (Sprint 55: `+43,382` lines, `+1,022` pub / `+304` priv = `+1,326` total theorems — single-sprint record; Boss 1 & Boss 2 remain honestly open so Minor `+0.1`)**:
    - **Unconditional `Origin-FastReject`, `0`-`COMM` `FanPtOneUnique` & `ctOmega` Sharpness Refutation (`55A`, `[实测]` + `[证伪]` + `[机证]`)**:
      - **[`UnconditionalZeroCommDetLinearRAM.lean`](./formalization/lean4/lean_pkg/UnconditionalZeroCommDetLinearRAM.lean) (`55A`, `11,830` lines, `196` pub / `85` priv = `281` theorems)**: **`[实测]`** verifies `BetaNoSelfLift` with **`0` violations** across `2,076` runs / `21,900+` deeply audited `0`-`COMM` β steps. **`[证伪]` + `[机证]`** dual pure-kernel sharpness counterexamples (`netBadCustom` and real `ctOmega` step `3→4`) prove that no post-`COMM` state invariant can imply `BetaNoSelfLift`. **`[机证]`** proves unconditional closed-UTLC **`0`-`COMM` `FanPtOneUnique`**, all-schedule (including `COMM`) **`Origin-FastReject` operational bisimulation** (directly certifying `55F` Rust `v0.8.5`!), unconditional step-0 closure, and reduces arbitrary-step `0`-`COMM` `DetLinearRAM` to two orthogonal subgoals (DR acyclicity + disconnected high-mark separation).
    - **Sound Two-Tier Strahler Trichotomy & `SharedNestCant` Siege (`55B`, `[证伪]` + `[实测]` + `[机证]`)**:
      - **[`TwoTierStrahlerQuasiPolyAndSiege.lean`](./formalization/lean4/lean_pkg/TwoTierStrahlerQuasiPolyAndSiege.lean) (`55B`, `16,300` lines, `429` pub / `37` priv = `466` theorems, `37/37` core declarations `100%` ZERO `Classical.choice`!)**: **`[证伪]` + `[实测]`** corrects `54B`'s unsound `ab`-zeroing metric: balanced trees `BalNest_g1_k1..k4` reach `stTT = 7` (`< log₂ u`), while non-commuting shared DAGs **`SharedNestCant_UA_k1..k7`** break the pure Strahler log bound at `stTT = 12 > log₂(u+1) = 10.64` — yet the break comes purely from shared overlap `d_ov`, with all `71/71` runs preserving **`max(stTT - d_ov) = 3`** (`1` on `SharedNestCant`), **`max(dd_superadd_c4_glb) = 0`**, and strictly polynomial compressed grammar **`LZ77 ≈ 4.16 k³`** (`48.12×` compression). **`[机证]`** proves the operational `LS10` Two-Tier Strahler Trichotomy (`DetPolyRAM` / `DetSubQuasiPolyRAM` / `DetQuasiPolyRAM`) and zero-slack bound $\text{st}_{\text{FF}} \le \lfloor\log_2(|D_{\text{quot}}|+1)\rfloor + d_{\text{ov}}$.
    - **First Standalone Lean Zero-`Classical.choice` Cole–Vishkin 6-Coloring `TurboDetLC` & `98.86%` `O(1)` Coverage (`55C`, `[机证]` + `[实测]`)**:
      - **[`DetColeVishkinLCPAndNativeTopSign.lean`](./formalization/lean4/lean_pkg/DetColeVishkinLCPAndNativeTopSign.lean) (`55C`, `2,398` lines, `69` pub / `35` priv = `104` theorems, `32/32` core theorems `100%` ZERO `Classical.choice`!)**: **`[机证]`** first standalone pure-`Init` Lean `4.24.0` formalization of deterministic **Cole–Vishkin 6-coloring locally consistent parsing (`TurboDetLC`)** — proving 4-round `64-bit → 6-color` proper coloring, block lengths strictly `∈ [2, 11]` with geometric halving, exact `(L=1, R=5)` local consistency, and canonical block agreement across arbitrary misaligned `CAT` trees. **`[实测]`** `114` closed terms / `49,112` steps with `0` diffs; `54A` `oa ≠ ob` eliminates **`91.09%`** of remaining `T3` escalations, lifting **Interface-3 `O(1)` coverage to `98.86%`** (`0` `T3` on all classic titans), while Native-Beta `TurboDetLC` collapses `12/12` `T_TopSign(Φ)` instances at `1.67–1.95` DAG ops/step.
    - **`0`-`COMM` Native-Beta Single-Wire `TopSign` `PSPACE`-Completeness & `0`-Axiom NB↔BF Mirror Duality (`55D`, `[机证]` + `[实测]`)**:
      - **[`NativeBetaTopSignAndPNPrecision.lean`](./formalization/lean4/lean_pkg/NativeBetaTopSignAndPNPrecision.lean) (`55D`, `2,147` lines, `86` pub / `14` priv = `100` theorems)**: **`[机证]` + `[实测]` MIRROR DUALITY** — proves **`0`-`COMM` Native-Beta single-wire `TopSign` is also `PSPACE`-complete** (`PR6_TopSign_NB(Φ)` `10/10` exact `7/8 < 1` vs `9/8 > 1`), and proves with **ZERO axioms (`∅`)** the exact `0`-`COMM` NB ↔ BF mirror duality: `utE_pr6` expands only in NB and collapses to `id` in BF, while `utExpLam` expands only in BF and collapses to `id` in NB — **each kills the other and both reveal `0` bits to `PN` observability under every closed context**. Also proves `dupLamFan` half-wall + `HasFanFloor` collapse `W_FC_Below1(k)`'s `2^k + 1` live wire down to `dSepStack = 1` in live `PN` collisions.
    - **Exact `ω = 3 < 4 = r_K = r_+ = r_NFA` Across All 3 `end_idx = 2` Families & Universal `∀ m` Parametric Separation (`55E`, `[机证]`)**:
      - **[`ExactRK4AndParametricUnfilteredSep.lean`](./formalization/lean4/lean_pkg/ExactRK4AndParametricUnfilteredSep.lean) (`55E`, `10,707` lines, `242` pub / `133` priv = `375` theorems)**: **`[机证]`** closes the **world's first global unfiltered closed-UTLC exact tight separation `ω = 3 < 4 = r_K = r_+ = r_NFA`** simultaneously across all three `end_idx = 2` families (`E2_Full_1681` `950`w, `Cpl_xL5_n4e2` `982`w, `Cpl_L5R2_n4e2` `1,034`w — **`3,964` pure-kernel certified unfiltered full-trace words** including Side A `Full_1464`!) over every `[OrderedFieldK K]` (with `4 ≤ r_K` over every `[FieldK K]`). Also proves **universal `∀ m : Nat` infinite parametric global unfiltered separation on BOTH sides** (`utParamSideA(m)` exact `3 < 4` and `utParamSideB(m)` exact `4 = r_K = r_+ = r_NFA`, `+2m` active words, `astSize = 42 + 13m`, with explicit constructive non-vacuity instantiations).
  - **PR #5–#8 Cleanly Merged Under `prototypes/`**:
    - `prototypes/dynamic_bk/` (**PR #5**), `prototypes/pspace_beta/` (**PR #6**), `prototypes/fan_observability/` (**PR #7**), and `prototypes/interleaved_fronts/` (**PR #8**).
  - **Foundation from v4.2–v4.22 (Sprints 31–54, `283` modules, strengthened by PR #1–#8)**: includes Sprint 54 (`54A` unconditional full-UTLC `OriginInvariant` & `oa ≠ ob ⇒ dup_comm` + `0`-`COMM` `HasFanFloorAll` + `NoWeightOpNet`; `54B` `HierSegSLP` & zero-`Classical.choice` `ddStrahler`; `54C` zero-randomness `TurboDetLC` `526.8×` & `TopSign ⟺ DetPolyRAM`; `54D` `0`-`COMM` `BetaFreeOpNet` single-wire `PSPACE`-completeness vs zero-axiom `PN`-observability barrier; `54E` algebraic bifurcation `Cpl_Full_1753` `1,148`w `3 < 4` vs `E2_Full_1681` `950`w `4 ≤ r_K`), Sprint 53 (`53E` `Full_1464` exact `r_K = 3 < 4 = r_+ = r_NFA` & universal `r_+ = r_NFA`; `53D` 2-query `TopSign` equivalence & `T_BF(k)` squeezing; `53C` zero-`Classical.choice` Highway #3 `F_2 ⋊ C_2`; `53B` 25-rule operational `LS10 → SymDag`; `53A` `HasFanFloor`), Sprint 52 (`52E` `Full_1464` separation; `52D` `[P, PSPACE]` sandwich; `52B` `compSegSLP_sym`; `52C` `JumpRope` near-linear bridge; `52A` Dual Inversion Symmetry `K I I ≡ F_c⁻¹`), Sprints 45–51 (`RangeTable_DAG`, Larsen 2012 & LWY 2018 strict absorption, `∀ k` `r_K = 2k < 3k = r_+ = r_NFA`, `OnlineGramCut_Q`), and Sprints 31–44 (`DiamondDepth`, PR #1–#4, `SemStCAS`, Boss-2 $\Omega(u^{3/2})$ 6-tier Lower-Bound Fortress, upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27), `PAPER_A`/`PAPER_B` blueprints, zero-Mathlib Razborov `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean`).
- **Upgraded Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.8.5`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `63/63` tests PASS `[已证]`/`[实测]`)**:
  - **Sprint 54A/55A Unconditional `O(1)` Origin Fast-Reject + Zero-`BitSlp` `RangeTable_DAG`**: elevates `origin_a != origin_b => COMM` into an unconditional machine-proved fast path (`orig_fast_comm` hit rate **`97.10%`** on `tests`, **`96.71%`** on `uni_tower2`, **`100.0%`** on titans), cutting **`3,144,711` L1 steps** on `tests` (`1,197/1,197`), **`9,961,014` L1 steps** on `uni_tower2` (`50/50`), and **`peak_bits → 0`** across `10/13` titan & ladder families. Cross-checked in 3-way exact `BitSlp` oracle mode (`audit-v085`) over **`12,883,861` audited events with `0` mismatches, `0` leaks, `0` heap growth, and `BetaQuery = 0`**.
  - **Sprint 54C/55C Pure-Safe Zero-Randomness `TurboDetLC` (`src/det_lc.rs`) + `8B RtHead` + Zero-`LOCK XCHG` `spine_jumps`**: 4-round Cole–Vishkin 6-coloring (`L=1, R=5`, `0` randomness, `0` modular hashing) crushes misaligned Sturmian **`FibWord(200)`** LCP by **`437.1×` hops (`336,117 → 769`) / `27,433.9×` wall time (`187.48 ms → 6.83 µs`)** with direct `BitSlabStore` DAG escalation (`detlc_lcp_bit_ropes`, `5.4×` faster end-to-end), while halving `RtHead` (`16B → 8B`), preserving **10/10 GPU/ASIC POD struct widths bit-for-bit**, and retaining Sprint `52C` `JumpRope` (`FibWord(1000)` `10` hops / `136.26×`).
  - **Same-Session AB+BA Head-to-Head (`18 / 23` Wins vs Unmodified `v0.8.4`)**: beats `v0.8.4` on every heavy 4T suite and titan — **`uni_tower2` 4T (`1.093×`, record `7.76 s`)**, **`tests` 4T (`1.044×`)**, **`tests_eal` 4T (`1.097×`)**, **`Comm4_Sq(2)` 4T (`1.390×`) / 1T (`1.219×`)**, **`Comm4_Sq(3)` 4T (`1.054×`)**, **`SqAltF0F1(6)` 4T (`1.036×`)**, **`Comm4_Sq(4)` 4T LIFO (`1.007×` u/s, `51.7K` vs `115.8K` `pkB`)**, and all ladders (`RC2^20` `1.096×`, `RC2^40` `1.078×`, `D(AltS1(6/8))` `1.096×`/`1.062×`, `TM_UA_UB(12)_KI3` `1.110×`). See [docs/in4in_gpu_slab_rs_v085_report.md](./docs/in4in_gpu_slab_rs_v085_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.7` (`engines/in4in_cuda_v07`, `JumpRope` Binary-Lifting + 64-Bit `RtHead::sym_mask` + Zero-Load Affine `RwNode`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` POD `static_assert` unchanged, `LOCAL: 0` across all 7 kernels, preserved untouched `[实测-GPU]`)**:
  - **`BetaQuery = 0`**, **`1,206/1,206` exact parity & `0` leaks**, **`3,969` E1 `Cut64` + `3,872` inline on-GPU E5 audits (`0` mismatches)**, **`34/34` (`100.0%`) Group D `pkZ = 0 & IO = 0 & fb = 0`**, **`2.236×` wall / `1.933×` exact SM cycles vs `v0.4`** (`SqAltF0F1(5)` **`1.056×`** vs same-session `v0.6`; E3 `15/15` **`1.254×`**; E4 `538/538` `tests` **`1.124×`**), and on-GPU `JumpRope` on **`FibWord(1000)`** achieving **`78.82×` (`pop1`) / `105.67×` (`popHalf`)** exact `clock64()` GPU speedup. See [docs/in4in_cuda_v07_report.md](./docs/in4in_cuda_v07_report.md) and [engines/in4in_cuda_v07/rtx4080_v07_results.json](./engines/in4in_cuda_v07/rtx4080_v07_results.json).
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

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(2..4)` & `SqAlt(5..6)` | `DoubleConj_m(8)` & `RC2^20/40` | `AltS1(14..16)` & `D(AltS1(6..8))` | `TurboDetLC` / `JumpRope` / `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.8.5 sound`, `0 unsafe`, `bQ=0`, `63/63`)** | **`0` L1 allocs** (`532/532`, `5.98 ms` 1T / **`2.41 ms` 4T, `1.097×`** vs `v0.8.4` AB+BA) | **`1,197/1,197`** (**`8.44 s`, `1.044×`** vs `v0.8.4`, **`97.10%` `oFC`**, `-3.14M` L1, `0` diffs) | **`50 / 50`** (**`8.26 s` (`7.76 s` best), `1.093×`** vs `v0.8.4`, **`96.71%` `oFC`**, `-9.96M` L1, `8B RtHead`) | `C4(2)` 4T: **`44.5 ms` (`1.390×`, `pkB=0`)**; `C4(3)` 4T: **`976 ms` (`1.054×`)**; `SqAlt(6)` 4T: **`1,084 ms` (`1.036×`)**; `C4(4)` 4T: **`211.9k u/s` (`1.007×`)** | `DC(8)`: **`6.14 ms` (`1.051×`, `pkB=0`)**; `RC2^20`: **`0.74 ms` (`1.096×`, `pkB=0`)**; `RC2^40`: **`1.19 ms` (`1.078×`, `pkB=0`)** | `AltS1(16)`: **`57.7 ms` (`1.026×`, `pkB=0`)**; `D(AltS1(6))`: **`6.07 ms` (`1.096×`, `pkB=0`)**; `D(AltS1(8))`: **`13.69 ms` (`1.062×`, `pkB=0`)** | `TurboDetLC` `Fib(200)`: **`769` hops (`437.1×` / `27,433.9×`, `6.83 µs`)**; `JumpRope` `Fib(1000)`: **`10` hops (`136.26×`)**; **`12.88M` audited `0` diffs** |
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
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.8.5 (63/63 tests, BetaQuery=0, 54A/55A unconditional O(1) orig_fast_comm + zero-BitSlp RangeTable_DAG + 8B RtHead + 54C/55C TurboDetLC Cole-Vishkin 6-coloring + JumpRope, 0 deps)
│   ├── in4in_cuda_v07/                        # Full-device RTX 4080 CUDA IN4IN-HW v0.7 (SM 8.9, JumpRope binary-lifting + 64-bit RtHead::sym_mask + zero-load affine RwNode, 1,206/1,206 parity, FibWord(1000) 105.67×, 34/34 pkZ=0 & IO=0, 2.236× Group D vs v0.4, preserved untouched)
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
│       ├── lean_pkg/                          # 288 unified zero-sorry Lean 4.24.0 modules (1,070,029 lines, 29,905 pub / 36,510 tot)
│       ├── verify_all_288.ps1                 # Windows one-command offline verifier (259 standalone + 29 upstream bridges)
│       ├── verify_all_288.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python/Lean research prototypes (incl. PR #4–#8: alts1_finite_state, dynamic_bk, pspace_beta, fan_observability, interleaved_fronts)
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint syntheses (incl. Sprint 55, 54, 53 & 52) & v0.8.5 / v0.8.4 / CUDA v0.7–v0.3 engine reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.8.5 (63/63 tests, BetaQuery=0, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release --test verification -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 288 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `259` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (259 standalone; add -UpstreamS8S10Lib <path> for all 288/288)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_288.ps1
```
```bash
# Linux / macOS (259 standalone; set S8S10_UPSTREAM_LIB=<path> for all 288/288)
bash ./formalization/lean4/verify_all_288.sh
```

### 3. Build & Run RTX 4080 CUDA `in4in_cuda_v07` (`JumpRope` + `RtHead::sym_mask` + `RangeTable_DAG`, Windows + RTX 4080 / SM 8.9)
```powershell
.\engines\in4in_cuda_v07\build_and_run.ps1
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 55)

With Sprint 55 setting a single-sprint formalization record (`+43,382` lines & `+1,326` theorems → **`288/288` modules / `1,070,029` lines / `36,510` zero-`sorry` theorems**) — certifying unconditional all-schedule `Origin-FastReject` & `0`-`COMM` `FanPtOneUnique` (`55A`), the sound zero-`Classical.choice` Two-Tier Strahler Trichotomy & `max(stTT - d_ov) = 3` (`55B`), the first standalone zero-`Classical.choice` Lean Cole–Vishkin 6-coloring `TurboDetLC` & `98.86%` `O(1)` coverage (`55C`), `0`-`COMM` Native-Beta single-wire `TopSign` `PSPACE`-completeness & zero-axiom NB↔BF mirror duality (`55D`), exact `ω = 3 < 4 = r_K = r_+ = r_NFA` across all three `end_idx = 2` families + universal `∀ m` parametric separation on both sides (`55E`), and shipping flagship Rust `in4in_gpu_slab_rs v0.8.5` (`63/63 PASS`, `12.88M` audited events `0` mismatches, `18/23` AB+BA wins, `TurboDetLC` `27,433.9×`, `55F`) — the remaining open frontier sharpens onto five decisive Sprint 56 walls:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)` (Three Sharpened Highways)**:
   - **Highway #1 (`55A → 56A`)**: close the two orthogonal `0`-`COMM` subgoals (all-schedule DR acyclicity ⇒ `BetaNoAppOutBack ∧ BetaNoArgVarLoop`, plus `0`-`COMM` box-pairing ⇒ `BetaNoDisconnHighMarkLift`) to complete unconditional `0`-`COMM` closed-UTLC `DetLinearRAM`.
   - **Highway #2 (`55B → 56B`, zero `Classical.choice`)**: build and formalize `SharedSegSLP` exploiting `max(stTT - d_ov) = 3` and polynomial `LZ77 ≈ 4.16 k³` on `SharedNestCant_UA_k1..k7` for a `d_ov`-amortized `DetPolyRAM`/`DetQuasiPolyRAM` bridge.
   - **Highway #3 (`55C → 56C`, zero `Classical.choice`)**: combine `55D`'s NB ↔ BF mirror duality with `55C`'s Cole–Vishkin 6-coloring `TurboDetLC` to formalize the dual-semantics `NB ∩ BF` ghost quotient (simultaneously killing both `0`-`COMM` single-wire `PSPACE` gadgets) and upgrade `TurboDetLC` to full multi-level $O(\log M)$ locally consistent grammars.
2. **Boss 2 — `NB ∩ BF` Red-Team & Global Unfiltered Rank Frontier (`55D` + `55E`)**:
   - **Dual-Semantics Red-Team (`55D → 56D`)**: test whether any closed-UTLC cyclic expander can survive BOTH Native-Beta and Beta-Free without paying an `Ω(2^d)` copy tax, and strengthen the live `PN`-collision `d_sep_stack` obstruction.
   - **Rank Frontier (`55E → 56E`)**: close Side-A's remaining two families (`utNestLK4D6E1(1715)` — testing `r_NFA = 4` vs a world-first gap-2 `r_K = 3 < 5 ≤ r_NFA` — and `Cpl_H7jK1_n4e1(1959)`) and prove operational all-`m` net-trace equivalence for `utParamSideA(m)` / `utParamSideB(m)` inside Lean.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
