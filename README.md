# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.14)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses (Sprints 31–42):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 37](./docs/sprint37_16track_dual_summit_synthesis.md) · [Sprint 38](./docs/sprint38_8track_boss_kill_synthesis.md) · [Sprint 39](./docs/sprint39_6track_paradigm_shift_synthesis.md) · [Sprint 40](./docs/sprint40_6track_boss1_and_lowerbound_fortress_synthesis.md) · [Sprint 41](./docs/sprint41_6track_boss1_siege_synthesis.md) · **[Sprint 42 (6-Track Pure-Semantic Boss-1 Synthesis)](./docs/sprint42_6track_semantic_boss1_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.14 — Sprint 46: 243/243 Zero-`sorry` Lean Modules / 27,511 Theorems, Flagship Beta-Free `in4in_gpu_slab_rs v0.8.0` (`40/40` PASS, `BetaQuery=0`, `tests` L1 `-49.2%`, `Min_B68F0_Lin` $u^{1.941}\to u^{1.089}$), `Rank.md`+`Turns.md` Lean Proof & `W_range ≤ 12` vs $V=5.49\times 10^{66}$ Paradox, `T44`/`HalfOverlap` Falsification + Constructive `ThetaOverlap(p)+PolyBase ⇒ DetPolyRAM`, `GramCut_NT+Rank` Crushing FIFO `AltS1` to `g_sol=3` + `CRT` Repair, Zero-Axiom ATG `§9.1` `W1` Sorting-Net Compiler & Bregman Contraction, & Unbounded Promise Rank Separation $r_K \le 2k < 3k \le r_+$ + Linear-Step P-Hardness of Interface 2/3)

- **Unified 243-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`243` modules / `813,100` lines / `21,946` public theorems + `5,565` private = `27,511` total theorems**, `Init`/`Std`-only (**`214` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **5 New Machine-Checked Standalone Modules in v4.14 (Sprint 46: `+16,440` lines, `+551` pub / `+50` priv = `+601` total theorems; Boss-1 not unconditionally closed so Minor `+0.1`)**:
    - **`PrefixAlt/Rank.md` + `PrefixTheory/Turns.md` Lean Proof, `V = poly(S)` Falsification & `W_range` Paradox (`46A`, `[机证]` + `[证伪]` + `[实测]`)**:
      - **`TwoEndedTurnsAndAlphabetReuse.lean` (`46A`, `2,111` lines, `70` pub / `0` priv = `70` theorems)**: Machine-proves `PrefixAlt/Rank.md` online alphabet reuse (exact high-ray invariance for both `beta` and `LN`), `PrefixTheory/Turns.md`'s two-ended `RP` bound ($W_{\text{range}} \le \min(B+J, B^2+V)$, $K_{\text{range}} \le G\min(B+J, B^2+V)$), and the `V = poly(S) ⇒ DetPolyRAM` bridge; empirically verified across `626` closed-UTLC runs (`17,595` PN parity checks, `0` mismatches) while **`[证伪]`** decisively falsifying `V = poly(S)` (`RC2^k` $2^{\Theta(u)}$ even on COMM-only queries, `AltS1(2..6)` ~`15–21×`/layer and `1.85×` worse under LIFO, `AltRec(5)` reaching **`V = 5.49 × 10^{66}`**) and uncovering the **`W_range` Paradox** (**`W_range ≤ 12`** across all `626` runs despite $V = 5.49\times 10^{66}$!).
    - **`T44` 44-Node Audit, `HalfOverlap` Falsification & Constructive `ThetaOverlap(p) + PolyBase ⇒ DetPolyRAM` (`46B`, `[机证]` + `[证伪]` + `[实测]`)**:
      - **`HalfOverlapReachabilityAnalysis.lean` (`46B`, `2,464` lines, `71` pub / `8` priv = `79` theorems, 100% constructive `[propext, Quot.sound]`)**: Audits `cdd102`'s 44-node `T44` (`ConjSh = 2`, tight `HalfOverlap` boundary `2·3+2 = 2·4`, kernel-verified 1-round reassociation `pa62 ; pa50 = pa65`), **`[证伪]`** falsifies PR #1 `HalfOverlap` (`p = 2`) on two independent closed-UTLC families (`PairDup_T44_T44` `p = 4` / `SemStCAS = 3`, `NestSZ3_d(3)[alt]` `p = 7`), uniform constant `BasePieceBound`, and physical `DiamondDepth = O(log n)` (`Ω(n)` linear escalation while semantic quotient `d_conj_quot ≤ 2`, `dd_amp_quot ≤ 3`, `SqFF = 0` freeze), and constructively proves the **`ThetaOverlap(p) + PolyBase ⇒ DetPolyRAM`** polynomial hierarchy for every `p ≥ 1` (and every rational `θ = r/s < 1`).
    - **`GramCut_NT + Rank` Crushing FIFO `AltS1(2..12)` to `g_sol = 3` & `cdd102/CRT` Single-Overlap Repair (`46C`, `[机证]` + `[实测]` + `[证伪]`)**:
      - **`SLPGrammarCutAutomata.lean` (`46C`, `2,039` lines, `67` pub / `13` priv = `80` theorems)**: Machine-proves order-isomorphism alphabet compaction, Block-RLE vs single-RLE exponential separation (`AltS1` 8-symbol block), and `GramStack` one-sided cut automaton soundness — empirically **`GramCut_NT + PrefixAlt/Rank`** crushes FIFO `AltS1(2..12)` from `b_min_solve = 3m` all the way to constant **`g_sol = 3`** (`0` mismatches); plus **`[证伪]`** + `[机证]` `cdd102/CRT` single-overlap (`d_ov = 1`) coprime period-LCM `p·q` lower bound (`p ≤ 4·cost`) refuting `44E`'s naive `d_ov = 1 ⇒ poly(P_slp)` conjecture and proving the constructive **`CRTMacro`** additive `O(p + q)` / `O(d)` repair.
    - **ATG `§9.1` `W1` Word-RAM Batcher Sorting-Net Compiler, Bregman Contraction & `§9` Near-Linear Collapse (`46D`, `[机证]` + `[证伪]`)**:
      - **`ATGW1SortingAndBregmanBK.lean` (`46D`, `6,771` lines, `252` pub / `5` priv = `257` theorems, zero custom axioms)**: Formalizes ATG's three core internal proof-methodology engines for `cdd101`: (1) `§9.1` Gurevich–Shelah RAM memory consistency ↔ sorted-adjacent equivalence, executable Batcher bitonic sorting network + Knuth 0–1 Principle, full bit-level `W1` Word-RAM → strictly trivalent zero-shared-memory local network compiler (`O(T log²(2T) w²)`), and conditional `PlanarSpectralBound` lower-bound transfer to `W1` Word-RAM; (2) `§12–§13` sharpened hinge-square Bregman identity over any `OrderedField K`, Fenchel box-optimality gap, and amortized probe-contraction termination in `⌈E₀/γ⌉` rounds; (3) `§9` constant-pass iterative motif compression near-linear collapse + exact sharpness counterexamples (`b = 0`, `q = 1/2`).
    - **Non-Right-Closed Promise Rank Separation $r_K \le 2k < 3k \le r_+$ & Linear-Step P-Hardness of Interface 2/3 (`46E`, `[机证]` + `[实测]` + `[证伪]`)**:
      - **`ReachablePromiseRankAndFrontProbe.lean` (`46E`, `3,055` lines, `91` pub / `24` priv = `115` theorems)**: Proves the sharp Ferrers obstruction against direct $4\times 4$ `M_4` embedding in $P_d$ while strictly breaking `45C`'s collapse on finite non-right-closed promises $(W_{\text{pos}}, B_{\text{neg}})$ over every ordered field $K$ via incomplete-Ferrers non-perfect conflict graphs (`C_5` on $\Sigma_2$: $r_K \le 2 < 3 \le r_+$; `W_5` on $\Sigma_6$: $r_K \le 3 < 4 \le r_+$; unbounded $\bigvee^k C_5$ on $\Sigma_{5k}$: **$r_K \le 2k < 3k \le r_+ = r_{\text{NFA}}$**), while empirically all terminating closed-UTLC monsters collapse to $r_{\mathbb{Q}} = r_+ = 2$; plus 0-axiom kernel-verified linear-step `CVP` **P-hardness** of Interface 2 (`COMM` direction) and Interface 3 (`ANN/COMM`) via zero-redex thunked Boolean gates and shared-DAG diamond circuits, alongside QBF-lifting obstructions (PR #7 beta-free invisibility + `2^n` structural quantifier copy-tax).
  - **PR #5–#8 Cleanly Merged Under `prototypes/`**:
    - `prototypes/dynamic_bk/` (**PR #5**): reachable UTLC bookkeeping witnesses, strict `ab = 0` β drop, and online dynamic BK comparison prototypes.
    - `prototypes/pspace_beta/` (**PR #6**): PSPACE-completeness of one designated native β bit on closed UTLC allAPP nets.
    - `prototypes/fan_observability/` (**PR #7**): skipping native β tests (`[w]X`) while preserving all 3-way fan comparisons, plus `ANN ⇒ equal group keys`.
    - `prototypes/interleaved_fronts/` (**PR #8**): free-group separation for directed keys on interleaved copying fronts, COMM-direction acyclicity, and lazy orientation deferral.
  - **Foundation from v4.2–v4.13 (Sprints 31–45, `238` modules, strengthened by PR #1–#8)**: includes Sprint 45 (`45A`+`45C` Monotone Subspace Flag Theorem $r_K(W) = r_+(W) = r_{\text{NFA}}(W) = r_{\text{CutChain}}(W)$ over every field $K$ & `Tower(m)` $\Omega(m)$-vs-$O(1)$ `AffineRunAutomaton`, `45F` real executable beta-free `concreteProjectedMachine` defeating `OneStep.lean` & unifying 3 Boss-1 pathways, `45D` zero-axiom multi-dimensional ATG `§1.2/§17/§18`, `45E` `0/641` PR #6 TQBF leak obstruction & `250/250` `Magnus/SA + k=1` fusion, `45B` 311-run `100.000%` beta-free 4-tier hybrid solver + honest FIFO `AltS1` `b_max` falsification), Sprint 44 (`44A` `0/2,350+` breakers for `ConjSh=0, SqFF=0, SemStCAS≤2` across `15,086` `V_amp` reconvergences; `44B` 25-rule `SqFF=0` non-self-squaring; `44C` `BFLW_QBF` 90.2% interior-disjoint conjugate-doubling vs `0/66` UTLC polarity obstruction; `44D` concrete `PAHomeo` `B`-subadditivity `DiamondDepth = O(log u) ⇒ DetPolyRAM` & `d_conj = O(log u) ⇒ DetQuasiPolyRAM`; `44E` `P_slp` disjoint-vs-overlap separation; `44F` 25-rule closed-UTLC box-provenance bridge), Sprint 43 (`43A` `osc_ff = 2, 3` refutation vs `SemStCAS ≤ 2` `0/1,371`; `43D` unconditional `G_amp(D / ≡_F)` acyclicity + `ConjSh` watershed `0/25` UTLC vs `11, 31, 51` `BFLW_QBF` + PR #1 `PieceEnvelope.linear` & `HalfOverlap ⇒ PieceEnvelope.quadratic`; `43B`/`43C` PR #3 separating `turns` from `osc`, documenting non-lossless headers, and proving lift-invariant `P ≤ anchored + 1 ≤ TV0 + 1`; `43E` hierarchical `PieceSLP` `P_slp ≤ 0.69u`; `43F` PR #2 `ProjectedMachine` conditional cost implications & `RawTraceRegression`), PR #4 (`prototypes/alts1_finite_state/`: family-specific online $O(n+t)$ finite-state fan & β decision prototype on `AltB68B0101_S1(m)` bypassing point evaluation), Sprint 42 (`42A` `557/557` closed-UTLC hunt vs `BFLW`, `42D` semantic-quotient `SemStCAS` collapsing `NestSZ3_d` to single element `g_8`, `42B` `20/25` `PAHomeo` non-amplifying rules, `42C` flat-1D `P_lad` falsification, `42E` Belk–Brown 1D vine vs bushy `BFLW`, `42F` 3-way trichotomy), Sprint 41 (`41E` `NestSZ3_d` & `Comm4_Sq` refuting 3/4 syntactic `Cat`-DAG proxies while `P_max = 8` stays constant, `41C` `dup_lam` Non-Backward-Transport immunity `0/3,648` on `dupPos.0`, `41F` concrete 25-rule S8S10-to-`PieceDAG` bridge, `41A/41B/41D`), Sprint 40 (completed Boss-2 $\Omega(u^{3/2})$ Lower-Bound Fortress: `40D` `Model_LocalPieceEval + BiDirMiM`, `40E` `Model_ReassocEval` + 7-tier strict separation, `40F` $d=2$ Pareto optimality; `40C` schedule-universal `B68_Flip` refutation of `NoCaseA_NonIdAb0Beta`; `40A` node-potential refutation; `40B` two-channel decomposition), Sprint 39 (`39F` 0-axiom `App_C1_SZ3` refutation of `StCAS_piece ≤ 1` + `M6`-free `GenPhiOK B` quintic rescue, `39E` unique `beta` orientation reversal, `39D` `open0` `caseB` preservation + `SELF_SUB I` refutation, `39A–39C` `ReAssoc39`/`DualEnd39` records & 100% `AltS1` schedule invariance), Sprint 38 (`38A` 0-axiom per-wire barrier & 2-bit Kirchhoff potential, `38B` `termMRef` refutation, `38C` $O(\log u)$ `DetQuasiPolyRAM`, `38E` `ORLC38` `3.45–8.26×` / `17.5×` beta / `35.1×` `sh=0` loop, `38G` `11,783` zero-KR `MatrixSLP` equal, `38H` `UTLC-CG2`), upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27), 2-hole `MatrixSLP` (`37J`), Schreier Følner amenability (`37M`), `PAPER_B_BLUEPRINT.md` (`37O`), unconditional `allLAPP` `O1–O4` grand slam (`36K`), `T5` refutation (`36I`), unconditional `R_cm = 0` (`36B`/`36M`), `Stab_F(1) ≅ F × F` (`36O`), zero-Mathlib Razborov (1992) `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean` (`35X`).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.8.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `40/40` tests PASS `[已证]`/`[实测]`/`[证伪]`)**:
  - Preserves **10/10 GPU/ASIC POD struct widths bit-for-bit** (`L0Slot=32B`, `L0BkSlot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`, `IOMsg=32B`, `0` extra bytes), `0` runtime heap growth, `0` leaks, and `0` certificate violations across all suites (`532/532` `tests_eal`, `1,197/1,197` `tests`, `50/50` `uni_tower2`, plus `944/1,197` halting non-DemandWalk `AllLapp` `tests`).
  - Upgrades `v0.7.0` with **`Germs` Beta-Free `CoalescedO1` (`[w]X`, `BetaQuery = 0`)**, **`FreeRack` `L1A` Origin Separation & $\mathrm{SL}_2(\mathbb{F}_{65521})$ Directed Group Keys**, and **`Cut64` `L1B` 64-bit register Thompson-$F$ interval cut** (`v08_sound()`, `v08_sound_sl2()`, and opt-in `v08_exp_l1a_ann()`).
  - **Measured gains (`v0.8.0` vs `v0.7.0`, apples-to-apples)**: **`BetaQuery = 0` (`-100%`)**, **`tests` (`1,197/1,197`) L1 steps `-49.2%` (`372.88M → 189.26M`, `1.22×` faster)**, **`Min_B68F0_Lin(8..24)` collapses $u^{1.941} \to u^{1.089}$ (`4.73×` fewer L1, `3.89×` faster, `-91.1%` `pkZ`)**, **`Comm4_Sq(3)` `1.78×` faster 4T (`-29.1%` L1, `-46.0%` `pkB`)**, **`SqAltF0F1(6)` `-63.2%` peak bits (`pkB`, `-9.6%` L1, `1.16×` faster)**, `Omega(200k)` `33,332/33,332` `SL_2` same-origin `COMM` kills in strict $O(1)$ RAM (`sound-sl2`), and opt-in **`exp-l1a`** (`0` false `ANN`s across `>2.9M` `kAn` hits) achieving **`AltS1(16)` `2.45×` faster (`-45.6%` L1)**, `uni_tower2` `-43.3%` L1 / `-79.9%` `pkB`, `DoubleConj_m(8)` `4.28×` (`pkZ=0`). See [docs/in4in_gpu_slab_v08_report.md](./docs/in4in_gpu_slab_v08_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.3` (`engines/in4in_cuda_v03`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` POD `static_assert` `[实测-GPU]`)**:
  - Real NVIDIA RTX 4080 silicon: batched `Omega(65,536×1,000)` **`1.758 GIPS` / `788.1 GB/s`** (`+10.1%` vs `v0.2`, `100%` coalescing), `tests_eal(65,536)` `532/532` exact BLC parity, `C2 C2 → C4` **`0.95 ms` (`84.2×` speedup, `IO=0`)**, **`DoubleConj_m(4..8)` 100% on-GPU zero-host-roundtrip (`m=8` `461.2 ms`, exact `C8` NF, `lcpC ~ m^{2.15}`)**, **`34/34` non-EAL full-device benchmarks 100% bit-for-bit parity & `0` leaks** (`Omega(100k)` `IO=0`, `ze=0`, `peak_ropes` `83.8×↓`). See [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md).
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`, `[实测]`/`[已证]`)**:
  - `6/6` `.spv` binaries verified under `spirv-val --target-env vulkan1.3`, live RTX 4080 Vulkan **`1.8004 GIPS`** on batched `Omega(16k×1k)`, plus 5-module (`1,672`-line) IEEE 1800-2017 SystemVerilog RTL + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `DoubleConj_m(8)` (`C8` NF) | `AltB68B0101_S1(14)` | `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.8.0 sound`, `0 unsafe`, `bQ=0`)** | **`0` L1 allocs** (`532/532`, `9.90 ms` 4T) | **`1,197/1,197`** (`189.3M` L1, **`-49.2%`** vs `v0.7`, `BetaQuery=0`) | **`50 / 50`** (`338.1M` L1, `exp-l1a`: **`-43.3%` L1 / `-79.9%` `pkB`**) | **`1.78×`** 4T (`-29.1%` L1, `-46.0%` `pkB`) | **`181.5k` L1** (`exp-l1a`: **`4.28×`**, `pkZ=0`) | `m=16`: **`-21.8%` L1** (`exp-l1a`: **`2.45×`**) | `200k`: **`33,332/33,332` `SL_2`** (`sound-sl2`, `0` leaks) |
| **RTX 4080 CUDA `in4in_cuda_v03` (`SM 8.9`, real GPU)** | **`65k` nets `5.92 ms`** (`532/532`, `100%` coal) | — | — | `10k`: **`1.65 s`** (`IO -86%`) | **`461.2 ms`** (100% on-GPU, `0` leaks) | `m=12`: **`2.15 s`** (100% on-GPU) | `65k×1k`: **`1.758 GIPS` / `788.1 GB/s`** (`100k`: `IO=0`) |
| **RTX 4080 Vulkan 1.3 SPIR-V (`in4in_vulkan_spirv_rtl`)** | — | — | — | — | — | — | `16k×1k`: **`1.8004 GIPS`** (`0` leaks) |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.3.8`)** | `5.9` / `2.3 ms` | `1,197/1,197` (`9.60 s`) | `50 / 50` (`9.93 s`) | `3.65 s` (1T) | — | — | `100k`: `16.97 ms` (`0` leaks) |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `10 ms` (`67.8%` unary) | `1,196` (`68.8%` unary) | — | **TIMEOUT** | **TIMEOUT** | **TIMEOUT** | `12` (`0` unary) |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.8.0 (40/40 tests, BetaQuery=0, 0 deps)
│   ├── in4in_cuda_v03/                        # Full-device zero-host-roundtrip RTX 4080 CUDA IN4IN-HW v0.3 (SM 8.9, 1.758 GIPS)
│   ├── in4in_cuda_v02/                        # Earlier RTX 4080 CUDA IN4IN-HW v0.2 baseline (1.596 GIPS)
│   ├── in4in_vulkan_spirv_rtl/                # Portable Vulkan 1.3 SPIR-V shaders + IEEE 1800-2017 SystemVerilog RTL + cycle sim
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.8 (Rope-Cert + RepMod + Deque, 26/26 tests)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 243 unified zero-sorry Lean 4.24.0 modules (813,100 lines, 21,946 pub / 27,511 tot)
│       ├── verify_all_243.ps1                 # Windows one-command offline verifier (214 standalone + 29 upstream bridges)
│       ├── verify_all_243.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python/Lean research prototypes (incl. PR #4–#8: alts1_finite_state, dynamic_bk, pspace_beta, fan_observability, interleaved_fronts)
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint 19–42 syntheses & reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.8.0 (40/40 tests, BetaQuery=0, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release --test verification -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 243 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `214` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (214 standalone; add -UpstreamS8S10Lib <path> for all 243/243)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_243.ps1
```
```bash
# Linux / macOS (214 standalone; set S8S10_UPSTREAM_LIB=<path> for all 243/243)
bash ./formalization/lean4/verify_all_243.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 46)

With Sprint 46's breakthroughs and honest falsifications (`46F`'s beta-free `in4in_gpu_slab_rs v0.8.0` cutting `tests` L1 by `-49.2%` with `BetaQuery = 0` and collapsing `Min_B68F0_Lin` to $u^{1.089}$, `46A`'s `Rank.md`+`Turns.md` Lean proof vs `V = poly(S)` falsification & `W_range ≤ 12` vs $V=5.49\times 10^{66}$ paradox, `46B`'s `T44`/`HalfOverlap` falsification vs frozen semantic quotient & constructive `ThetaOverlap(p)+PolyBase ⇒ DetPolyRAM`, `46C`'s `GramCut_NT+Rank` crushing FIFO `AltS1(2..12)` to `g_sol = 3` & `CRT` single-overlap repair, `46D`'s zero-axiom ATG `§9.1` `W1` sorting-net compiler + Bregman contraction + `§9` collapse, and `46E`'s non-right-closed promise rank separation $r_K \le 2k < 3k \le r_+$ + linear-step P-hardness of Interface 2/3), the remaining open frontier is narrowed to **2 surgical atomic targets**:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)` (Interface 2 & Interface 3 Complexity)**: Establish a machine-checked step-inductive proof on `concreteProjectedMachine` (`45F`) of either **deduplicated `W_range = poly(S)`** resolving the `46A` paradox (`W_range ≤ 12` vs $V = 5.49\times 10^{66}$), **quotient `ThetaOverlap(p)` / `d_conj_quot = O(log u)`** (`46B`), **universal `GramCut_NT + Rank` soundness & polynomial grammar budget** (`46C`), or **non-periodic composition-DAG compression beyond `CRTMacro`** (`46C`) across all reachable closed-UTLC S8S10 nets — or conversely lift `46E`'s linear-step `CVP` P-hardness to a polynomial-step PSPACE/NL/NC lower bound bypassing both PR #7 beta-free invisibility and `2^n` structural quantifier copy-tax (`46E`).
2. **Boss 2 — Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` & Full UTLC)**: Unconditional $\Omega(u^{3/2})$ lower bounds seal all 6 restricted point-evaluation tiers up through `Model_ReassocEval` (`40D–40F`), and `46F` demonstrates that even with `BetaQuery = 0` AND `100%` same-origin `ANN` bypass (`exp-l1a`), `AltB68B0101_S1(4..16)` still scales superlinearly ($O(m^{1.96})$) due to cross-origin `COMM` `<`/`>` direction ordering beyond `Cut64`; bridging `46D`'s `W1` sorting-net/Bregman machinery or generalizing PR #4 (`prototypes/alts1_finite_state/`) to unconditional near-linear online BK on full UTLC remains open.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
