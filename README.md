# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.20)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses:** [Sprint 31–41](./docs/sprint41_6track_boss1_siege_synthesis.md) · [Sprint 42](./docs/sprint42_6track_semantic_boss1_synthesis.md) · **[Sprint 52 (6-Track Synthesis, `v4.20` 33,060-Theorem Milestone & CUDA `v0.6`)](./docs/sprint52_synthesis_zh.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.20 — Sprint 52: **273/273 Zero-`sorry` Lean Modules / 33,060 Theorems (33k Milestone!)**, Historic First-Ever Pure-Kernel Global Unfiltered `Full_1464` `r_K = 3 < 4 ≤ r_+ = r_NFA` Separation, `[P, PSPACE]` Interface-2/3 Complexity Sandwich + `Interface 3 + DirOracle ≤ CompWP(F_2) ∈ P`, Zero-`Classical.choice` Two-Tier `ddMul` Highway #2 Rescue, `JumpRope` `7`-Hop `FibWord(1000)` `M`-Independent Near-Linear Bridge, Dual Inversion Symmetry `K I I ≡ F_c⁻¹` & Anti-Deferral Laws, & Upgraded RTX 4080 CUDA `in4in_cuda_v06` (`34/34` `100%` `pkZ=0 & IO=0`, `1.952×` Group D Speedup))

- **Unified 273-Module Zero-`sorry` Lean 4.24.0 Formalization — `33,060` Theorems (`formalization/lean4/`, `[机证]`)**:
  - **`273` modules / `961,332` lines / `27,056` public theorems + `6,004` private = `33,060` total theorems**, `Init`/`Std`-only (**`244` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **5 New Machine-Checked Standalone Modules in v4.20 (Sprint 52: `+23,014` lines, `+783` pub / `+89` priv = `+872` total theorems; Boss 1 & Boss 2 remain honestly open so Minor `+0.1`)**:
    - **Historic First-Ever Global Unfiltered Full-Trace Closed-UTLC `r_K = 3 < 4 ≤ r_+ = r_NFA` Separation (`52E`, `[机证]` + `[实测]` + `[开放]`)**:
      - **[`GlobalUnfilteredH7RankSeparation.lean`](./formalization/lean4/lean_pkg/GlobalUnfilteredH7RankSeparation.lean) (`52E`, `4,593` lines, `136` pub / `38` priv = `174` theorems)**: **`[机证]` HISTORIC MILESTONE** — via `withStrictInt` strict GMP evaluation inside the pure Lean `4.24.0` kernel (zero `native_decide`), proves over **EVERY ordered field `[OrderedFieldK K]`** exact **`r_K = 3 < 4 ≤ r_+ = r_NFA`** on the **ENTIRE UNFILTERED `1,464`-step FIFO trace** `(W_Full1464, B_Full1464)` of 32-cell closed UTLC `utNestLK4D5E1` (**`499` positive + `499` negative = `998` words, ZERO subset filtering, ZERO truncation**, involution-symmetric `B w ↔ W(w⁻¹)`, `0` `RationalNet` diffs; explicit `3×3` integer WFA `full1464Rep3 K` with `90` active matrices including rank-2 `M[92]`, `138` $I_3$, `120` $0_3$ — `theorem_Full1464_global_unfiltered_exact_rK_3_vs_rplus_4`), alongside a complete 3-tier 3D Unipotent Chen-2 hierarchy (`H7_alone`, `H7_sym`, `H7_cone` `148` words). Also proves schedule-independent causal-cone `K_3` obstruction (`theorem_causal_cone_k3_blocks_all_schedules` blocking global unfiltered `ω = 2 < 3 = χ` on both known `C_5` witnesses across all schedules) and 7-core `Join^2 C_5` necessity (`11,838` 7-core `C_5`s inspected with `maxCommonN = 0`).
    - **`[P, PSPACE]` Interface-2/3 Complexity Sandwich, Non-`U(F)` High-Ray Crucible & `Interface 3 + DirOracle ≤ CompWP(F_2) ∈ P` (`52D`, `[机证]` + `[证伪]` + `[实测]` + `[开放]`)**:
      - **[`Interface23ComplexitySandwichAndNonUFCrucible.lean`](./formalization/lean4/lean_pkg/Interface23ComplexitySandwichAndNonUFCrucible.lean) (`52D`, `3,802` lines, `155` pub / `0` priv = `155` theorems)**: **`[机证]`** proves the complete complexity sandwich **`NL ⊆ P ≤ Interface 3 ≤ Interface 2 ≤ CompPointEval_BetaFreeOpNet(F) ⊆ CompPointEval(F) = PSPACE`** (linear-step active-front `STCON`/`CVP` compilation + from-scratch `1/3–2/3` CNF heavy-subtree separator proving `DSPACE(O((n+u)²)) ⊆ PSPACE`). Proves `50A`'s `slpZ0 j ∈ P` (periodic orbit jumping `3.8–5.5 μs` up to `j = 60`) and **`[证伪]`** refutes every naive non-`U(F)` high-ray escape via four proved obstructions (`{L^{3j}(utUA)}` free abelian $\mathbb{Z}^m$ collapse & Free-End Invisibility, `utS509^{2^k}` exact `COMM = 2^{k+1}-1`, `BFLW_F_Stream` `Θ(4^d)` vs finite `S_5` linear collapse, un-fused `3-SAT`/`TQBF` `Ω(2^n)`). **Major Structural Breakthrough**: via reflection algebra $W = *_o C_2$, proves **`Interface 3 + DirOracle ≤ CompWP(F_2) ∈ P`**, isolating **Interface-2 `COMM`-Direction Recovery (`<` vs `>`)** as the exact remaining gap in `[P, PSPACE]` (witnessed by `M0@51 (+1)` vs `M1@58 (-1)`).
    - **Symmetric `compSegSLP_sym`, `dd_amp_quot_segslp` Siege Refutation & Zero-`Classical.choice` Two-Tier `ddMul` Highway #2 Rescue (`52B`, `[机证]` + `[证伪]` + `[实测]`)**:
      - **[`SymmetricSegSLPCompositionAndSiege.lean`](./formalization/lean4/lean_pkg/SymmetricSegSLPCompositionAndSiege.lean) (`52B`, `10,325` lines, `314` pub / `5` priv = `319` theorems)**: **`[机证]`** formalizes fully symmetric online composition `compSegSLP_sym` (zero unrolling of `G2`, `22/22` tests `0` mismatches) and automatic $O(1)$ `.affineRepeat` self-squaring `compSegSLP_self_square_O1` (`OrbitBox_Ruler3_Sq` stays constant `23` rules while compressing `1,860` pieces). **`[证伪]`** refutes BOTH `dd_amp_quot_segslp ≤ 3` and `O(log u)` empirically (`TM_UA_UB(24)_KI3` hits `dd = 16 > log₂(2027)` at `u = 2,027`) AND formally (`theorem_refute_const_and_log_dd_amp_segslp` via `bumpChainDeriv` `Ω(m)`), and refutes strict `P_segslp / u ≤ 1` (`evo_ast_5 = 1.3562`, though `P_segslp = O(u)` survives `170/170` runs). **`[机证]` Zero-`Classical.choice` Highway #2 Rescue**: separates `O(1)` additive drift (`≤ δ`) from multiplicative amplification via **Two-Tier Multiplicative Depth `ddMul(M, δ)`**, proving `theorem_bumpChain_ddMul_zero`, `theorem_two_tier_quotient_dd_mul_bound`, and zero-`Classical.choice` (`[propext, Quot.sound]`) capstone `theorem_symmetric_segslp_quotient_detPolyRAM` (`170/170` LS10 runs satisfy `max(dd_mul_d8) = 2`, `max(dd_superadd) = 3`).
    - **Persistent Left-Spine Binary-Lifting `JumpRope` & `M`-Independent Near-Linear `O(N · log^{2a+b+1} N)` Bridge (`52C`, `[机证]` + `[证伪]` + `[实测]`)**:
      - **[`LeftSpineJumpNearLinearRangeTable.lean`](./formalization/lean4/lean_pkg/LeftSpineJumpNearLinearRangeTable.lean) (`52C`, `1,906` lines, `60` pub / `0` priv = `60` theorems, `27/27` audited theorems `100%` ZERO `Classical.choice`!)**: **`[机证]`** shatters Sprint 51C's `Ω(log M)` AVL height wall via persistent dual-spine binary-lifting jump tables (`≤ ⌊log₂(|D|+1)⌋ + 1` pointers/node, zero dependence on `M`): on `FibWord(1000)` ($M = 7.033 \times 10^{208}$), `pop1` drops from **`998` AVL steps to `7` hops (`142.6×` reduction!)**, and across all `46` closed-UTLC benchmarks (`7,710` `RationalNet` steps, `0` diffs), `pop_max ≤ 0.93 · log₂ |D|`. Proves the `M`-independent near-linear bridge **`O(N · log^{2a+b+1} N)`** (`O(N · log N)` for `a = b = 0`; `theorem_left_spine_jump_m_independent_near_linear`), while honestly proving strict-AVL `join` `Ω(log M)` (`theorem_strict_avl_join_omega_logM_barrier`) and arbitrary-offset power-free `Θ(log² M)` Sturmian `lcp` sharpness barriers.
    - **Single-Lambda Contraction Refutation, Exact Dual Inversion Symmetry (`K I I ≡ F_c⁻¹`) & Surviving Beta-Free Conservation Laws (`52A`, `[证伪]` + `[机证]` + `[实测]`)**:
      - **[`BetaFreeContractionAndAntiDeferral.lean`](./formalization/lean4/lean_pkg/BetaFreeContractionAndAntiDeferral.lean) (`52A`, `2,388` lines, `118` pub / `46` priv = `164` theorems)**: **`[证伪]` + `[机证]`** refutes BOTH single-`λ` contraction and `0`-`COMM` Beta-Free contraction at `astSize = 8..9` (`utKII = K I I` & `utExpLam` yield the **exact global inverse `genKII = x²[X]X ≡ F_c⁻¹`** in `0` `COMM`s, establishing **Dual Inversion Symmetry** between Native Beta and Beta-Free `[w]X` and synthesizing `65`-piece `slpZ0_BF(4)` & `BF_TQBF` with `0` `COMM`s!). **`[机证]`** proves four surviving `OpNet` conservation laws (`0` violations across `1,089,492` live wire-step checks) — Depth-Support, Low-Region Ceiling, Fan-Ceiling `wf(1) ≤ φ(nid)+1`, `B_a(f_o)` readout collapse `w(1) ≤ 1`, general Depth-0 conjugation erasure, and Box-Boundary High-Ray Collapse — freezing all `135` `0`-`COMM` traces at `W_ext ≤ 5, sq_dWext ≤ 3`, contrasted against multi-node `Depth1_s509_Conj(j)`'s exact exponential copy-tax `dup_comm(j) = 2^{j+2} + 1`.
  - **PR #5–#8 Cleanly Merged Under `prototypes/`**:
    - `prototypes/dynamic_bk/` (**PR #5**), `prototypes/pspace_beta/` (**PR #6**), `prototypes/fan_observability/` (**PR #7**), and `prototypes/interleaved_fronts/` (**PR #8**).
  - **Foundation from v4.2–v4.19 (Sprints 31–51, `268` modules, strengthened by PR #1–#8)**: includes Sprint 51 (`51A` `slpZ0` blocked `349/349`, `CommK_LinearW1` `sq_dWext = Θ(√u)` refutation & `sq_dWext ≤ poly ⇒ DetPolyRAM`; `51B` pure-kernel `LS10_SqFF = 0` refutation via `utDirectUA3KI3` & constructive `compSegSLP`; `51C` `38/38` zero-`Classical.choice` persistent AVL `CompRope` & unconditional `H_rope ≤ O(N)` discharge; `51D` PR #6 `U(F) ≡ id` total collapse under Beta-Free `[w]X` & `0/38` sign flips; `51E` `8/9/10`-word $C_5$ involution dichotomy, first two real involution-symmetric triangle-free $C_5$s & first global unfiltered `ω = 3 < 4 = χ` via $H_7$), Sprint 50 (`50A–50E` `RangeTable_DAG`, Larsen 2012 & LWY 2018 strict absorption, `∀ k` `r_K = 2k < 3k = r_+ = r_NFA`), Sprints 45–49 (`Monotone Subspace Flag`, `concreteProjectedMachine`, `OnlineGramCut_Q`, Fredman–Saks chronogram), and Sprints 31–44 (`DiamondDepth`, PR #1–#4, `SemStCAS`, Boss-2 $\Omega(u^{3/2})$ 6-tier Lower-Bound Fortress, upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27), `PAPER_A`/`PAPER_B` blueprints, zero-Mathlib Razborov `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean`).
- **Upgraded Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.6` (`engines/in4in_cuda_v06`, Proved-Sound Compressed `RangeTable_DAG` + 64-bit `RwAff` + 16.15 KiB `__shared__` Overlay + 8B Zero-Load `RtRecSlot`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` existing POD `static_assert` unchanged, `LOCAL: 0` `[实测-GPU]`)**:
  - Ports Track `50C` (`CompressedRangeTableDAG.lean`) + Track `51F` (`in4in_gpu_slab_rs v0.8.3` `RangeTable_DAG`) into stackless, zero-recursion, zero-`malloc` CUDA device code ([`in4in_rangetable_device.cuh`](./engines/in4in_cuda_v06/in4in_rangetable_device.cuh)) wired inline into `k_in4in_full_device_reduce` **before** `WaitPair` / `BitSlp` / Z-Trie allocation — preserving **zero growth (`0 B`) on all 11 pre-existing core ABI POD structs**, **bit-identical SASS** on all 3 batched throughput kernels (`117.87×` allocator, `1.345 GIPS` `Omega`, `532/532` `tests_eal`), and leaving `in4in_cuda_v03/`, `in4in_cuda_v04/`, and `in4in_cuda_v05/` untouched for reproducibility.
  - **Real NVIDIA RTX 4080 same-session head-to-head (`v0.6` vs `v0.5`, `v0.4` & `v0.3`)**:
    - **`BetaQuery = 0`** across every run, **`1,133/1,133` exact BLC parity & `0` leaks** + `3,969/3,969` GPU `Cut64` + **`3,872/3,872` inline on-GPU `RangeTable_DAG` vs `BitSlp` E5 soundness audit (`13/13` PASS incl. Gate-2 `D(AltS1(3,4,6))` & closed-UTLC witnesses, `0` mismatches)**.
    - **`34/34` (`100.0%`) Group D benchmarks hit exact `pkZ = 0`, `IO = 0`, `pkBigLimbs = 0`, `fb = 0`, `sc = 0`, `tf = 0`** — obliterating all three `v0.5` regressions: **`SqAltF0F1(5)` `10,393.25 ms`** (**`2.34×`** wall / `2.20×` cyc vs `v0.4`, **`2.57×`** wall / `2.51×` cyc vs `v0.5`, **`-92.1%` L1**, `pkZ: 322,939 → 0`, `fb: 20 → 0`), **`RC2^20 / RC2^40` `43.80 / 89.50 ms`** (**`2.47× / 3.01×`** vs `v0.4`, **`11.58× / 5.60×`** vs `v0.5`, `pkZ = 0, fb = 0`), **`DoubleConj_m(8)` `479.72 ms`** (**`1.54×`** vs `v0.4`, **`1.51×`** vs `v0.5`, `-43.1% / -72.4%` L1, `pkZ = 0`), plus **`AltS1(14)` `2.06×`** (`-81.2%` L1), **`D(AltS1(6))` `2.09×`** (`-64.9%` L1), **`Comm4_Sq(2)` `1.62×`** (`-79.8%` L1), **`FC10_4step` `1.92×`**.
    - **33-benchmark Non-Omega Group D Aggregate**: **`1.952×` wall / `1.869×` exact SM cycles vs `v0.4`** (**`1.836×` wall / `1.827×` SM cycles vs `v0.5`**) with **`-82.8%` L1 steps**, **`-100%` `pkZ` & `IO`**, **`-99.2%` `pkB`**, and **`37.7×` wall / `39.5×` cyc** vs naive unconditional `[w]X` in E2! See [docs/in4in_cuda_v06_report.md](./docs/in4in_cuda_v06_report.md) and raw telemetry [engines/in4in_cuda_v06/rtx4080_v06_results.json](./engines/in4in_cuda_v06/rtx4080_v06_results.json).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.8.3`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `51/51` tests PASS `[已证]`/`[实测]`)**:
  - Preserves **10/10 GPU/ASIC POD struct widths bit-for-bit**, `BetaQuery = 0`, `0` runtime heap growth, `0` leaks, and `0` certificate violations across `532/532` `tests_eal`, `1,197/1,197` `tests`, `50/50` `uni_tower2`, and full `audit-v083` (`0` mismatches).
  - Crushes all 4 former regressions (`RC2^40` **`5.09×`**, `SqAltF0F1(5)` **`2.41× / -91.0%` L1**, `DoubleConj_m(8)` **`2.24×`**, `AltS1(16)` **`1.16× / -81.3%` L1**, `D(AltS1(6))` **`1.18× / 1.44×`**) and ranks **#1 fastest on all 3/3 real-world 4T suites** (`tests_eal` 4T `1.81 ms`, `tests` 4T `6.62 s` `-8.44%` L1, `uni_tower2` 4T `7.18 s` `-35.06%` L1). See [docs/in4in_gpu_slab_v083_report.md](./docs/in4in_gpu_slab_v083_report.md).
- **Previous RTX 4080 CUDA `IN4IN-HW v0.5`, `v0.4` & `v0.3` Baselines (`engines/in4in_cuda_v05`, `v0.4`, `v0.3`, preserved untouched for reproducibility `[实测-GPU]`)**:
  - `v0.5` (`GramCut_Q` + $O(1)$ `RwAff`, `31/34` `pkZ = 0`, `1.20×–1.67×` vs `v0.4`, `3,529/3,529` E5 audit): [docs/in4in_cuda_v05_report.md](./docs/in4in_cuda_v05_report.md).
  - `v0.4` (beta-free `CoalescedO1` + `FreeRack` + `Cut64`, `BetaQuery = 0`, `1,115/1,115` parity, `Min_B68F0_Lin(32)` `5.07×`): [docs/in4in_cuda_v04_report.md](./docs/in4in_cuda_v04_report.md).
  - `v0.3` (baseline batched `Omega(65,536×1,000)` `1.758 GIPS` / `788.1 GB/s`, `532/532` `tests_eal`, `34/34` Group D): [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md).
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`, `[实测]`/`[已证]`)**:
  - `6/6` `.spv` binaries verified under `spirv-val --target-env vulkan1.3`, live RTX 4080 Vulkan **`1.8004 GIPS`** on batched `Omega(16k×1k)`, plus 5-module (`1,672`-line) IEEE 1800-2017 SystemVerilog RTL + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(2..3)` & `SqAlt(5)` | `DoubleConj_m(8)` & `RC2^40` | `AltS1(14..16)` & `D(AltS1(6))` | `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.8.3 sound`, `0 unsafe`, `bQ=0`, `51/51`)** | **`0` L1 allocs** (`532/532`, **`5.31 ms` 1T / `1.81 ms` 4T #1**, `1.10×`) | **`1,197/1,197`** (**`6.62 s` #1**, `1.07×` vs `v0.8.2`, **`173.3M` L1 `-8.44%`**, `sc=0`) | **`50 / 50`** (**`7.18 s` #1**, **`219.5M` L1 `-35.06% / -118.5M`**, `fb=0, sc=0`) | `SqAlt(5)` 1T: **`166.3 ms` (`2.41×`, `-91.0%` L1, `pkZ=0`)**; `C4(2)` 1T: **`31.8 ms` (`1.29×`, `-73.7%` L1)**; `C4(3)` 4T: `943.5 ms` | `DC(8)`: **`5.52 ms` (`2.24×`, `-63.9%` L1, `pkZ=0`)**; `RC2^40`: **`1.16 ms` (`5.09×`, `fb=0, pkZ=0`)** | `AltS1(16)` BF: **`46.45 ms` (`1.16×`, `-81.3%` L1, `pkZ=0`)**; `D(AltS1(6))`: **`5.50 ms` (`1.18×`/`1.44×`, `-60.5%` L1)** | `200k`: **`0` leaks** (`O(1)` RAM; `33,332/33,332` `SL_2` in `v083_sound_sl2`) |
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
│   ├── in4in_cuda_v06/                        # Upgraded full-device RTX 4080 CUDA IN4IN-HW v0.6 (SM 8.9, RangeTable_DAG + 64-bit RwAff + 16.15 KiB SRAM overlay, 34/34 pkZ=0 & IO=0, 1.952× Group D)
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.8.3 (51/51 tests, BetaQuery=0, RangeTable_DAG + i64 RwAff + EvalZero, 0 deps)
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
│       ├── lean_pkg/                          # 273 unified zero-sorry Lean 4.24.0 modules (961,332 lines, 27,056 pub / 33,060 tot)
│       ├── verify_all_273.ps1                 # Windows one-command offline verifier (244 standalone + 29 upstream bridges)
│       ├── verify_all_273.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python/Lean research prototypes (incl. PR #4–#8: alts1_finite_state, dynamic_bk, pspace_beta, fan_observability, interleaved_fronts)
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint syntheses (incl. Sprint 52) & v0.8.3 / CUDA v0.6 / v0.5 / v0.4 engine reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.8.3 (51/51 tests, BetaQuery=0, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release --test verification -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 273 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `244` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (244 standalone; add -UpstreamS8S10Lib <path> for all 273/273)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_273.ps1
```
```bash
# Linux / macOS (244 standalone; set S8S10_UPSTREAM_LIB=<path> for all 273/273)
bash ./formalization/lean4/verify_all_273.sh
```

### 3. Build & Run Upgraded CUDA `in4in_cuda_v06` (`RangeTable_DAG`, Windows + RTX 4080 / SM 8.9)
```powershell
.\engines\in4in_cuda_v06\build_and_run.ps1
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 52)

With Sprint 52 pushing the formal library past the **33,000-theorem milestone (`33,060` zero-`sorry` Lean `4.24.0` theorems across `273/273` modules, `961,332` lines)** while achieving the historic first-ever pure-kernel global unfiltered `Full_1464` `r_K = 3 < 4 ≤ r_+ = r_NFA` separation (`52E`), proving the complete `[P, PSPACE]` Interface-2/3 complexity sandwich and `Interface 3 + DirOracle ≤ CompWP(F_2) ∈ P` (`52D`), rescuing Highway #2 with zero-`Classical.choice` Two-Tier `ddMul` (`52B`), smashing the `Ω(log M)` height wall via `JumpRope` (`52C`), uncovering Beta-Free Dual Inversion Symmetry `K I I ≡ F_c⁻¹` + surviving `OpNet` conservation laws (`52A`), and shipping RTX 4080 CUDA `in4in_cuda_v06` with `34/34` `pkZ = 0 & IO = 0` and `1.952×` Group D speedup (`52F`), the remaining open frontier is narrowed to **four razor-sharp channels** across Boss 1 & Boss 2:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)` (Three Surviving Highways)**:
   - **Highway #1 (`51A` + `51C` + `52A`)**: `sq_dWext ≤ poly(N) ⇒ DetPolyRAM(N)` — establish unconditional `0`-`COMM` `W_ext ≤ O(1)` on all closed UTLC nets (even with exponential-piece `slpZ0_BF(j)`) plus a multi-node depth `≥ 1` active-front anti-deferral law.
   - **Highway #2 (`52B`, zero `Classical.choice`)**: `ddMul(M, δ) = O(log u) ⇒ DetPolyRAM` — stress-test Two-Tier multiplicative depth `ddMul` (`≤ 2` across `170/170` LS10 runs) and prove direct end-to-end operational soundness from `OpNet`/`LS10` rules into `SymDag`.
   - **NEW Highway #3 (`52C` + `52D`)**: `Interface 3 + DirOracle ≤ CompWP(F_2) ∈ P` — reduces Boss 1 to **Interface-2 `COMM`-direction recovery `DirOracle` (`<` vs `>`)** and its dyadic separation precision `d_sep(g)` on closed UTLC!
2. **Boss 2 — Deterministic Near-Linear Conjecture A & Single Surviving Narrow Gate (`52C` + `52D` + `52E`)**:
   - On the hardness side, with all 6 restricted tiers, ATG, 1D/2D dynamic cell-probe (Larsen 2012 & LWY 2018), PR #6 `U(F)`, and naive non-`U(F)` high-ray gadgets absorbed or sealed, the sole surviving conditional hardness gate is encoding `NP`/`PSPACE` or doubly-exponential precision squeezing `|g(1) - 1| ≤ 2^{-2^{\Omega(u)}}` directly inside Interface-2 `COMM` directions without paying `Ω(2^n)` copy-tax.
   - On the upper-bound side, lifting `52C`'s `M`-independent `JumpRope` `O(N · log^{2a+b+1} N)` bridge to worst-case arbitrary-offset `lcp`/`canonicalCmp` and unconditional `W_ext_dag ≤ polylog(N)` remains open; on the rank frontier (`52E`), pushing `Full_1464` to an exact `= 4` NFA tight bound (or wider gap `4 < 5`) and discovering a triangle-free-cone `C_5` or real closed-UTLC induced `Join^2 C_5` remain open.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
