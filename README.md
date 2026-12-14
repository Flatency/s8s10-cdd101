# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.2)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Latest Master Syntheses (Sprints 31–34):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md)

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.2 — Sprints 31–34)

- **Unified 127-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`127` modules / `415,105` lines / `9,715` public theorems (`13,050` total)**, `Init`/`Std`-only (**`105` standalone + `22` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **39 New Machine-Checked Modules in v4.2 (Sprints 31–34: `26` standalone + `13` live upstream bridges)**:
    - **Four Independent Mutually-Exclusive `DetPolyRAM` / `QuasiPolyRAM` Closure Routes + Adversarial Falsifications**: `S8S10ReachableStrictFFInduction.lean` (25-rule induction `maxStrictDepth ≤ 2 + K`), `S8S10SameSlotOverlapInduction.lean` (unconditional 8-rule induction `max_ovNE_C = 1`), `PlanarBoxWindingTopologicalK.lean`, `UTLCCompensatedBetaSharpBoundary.lean` (`5,652` closed-UTLC red-team runs `0` breaks of `K = 0`), `S8S10SharedDAGSelfAmpBarrier.lean`, `UnifiedUTLCPolyRAMBridge.lean`, `PolarizedBoxParenthesisDepthLaw.lean`, `BetaStrippingDiamondDepthLaw.lean`, `LogLogDepthQuasiPolyToPolyRAM.lean`, plus Sprint 34's sharp falsifications & refinements: `GoIContextSemanticsSiblingBound.lean` (`[证伪]` naive flat LIFO; `[实测]` GAL92 0-level bilateral LIFO `161/161` & `levelInversions = 0 ⇒ 6th-deg DetPolyRAM`), `BetaFirstNoStrippingInduction.lean` (`[证伪]` `beta_first` `d_align = O(1)` via `M1_Iter(k)`; `[实测]` `fifo` `260/260` `d_align = 0`), `LinearLogicBoxResonanceBound.lean` (`[证伪]` naive `R_cc = O(1)` via `Y30_nest(k)`; `[实测]` `532/532` `R_zz = 0 & R_ca ≤ 1`, `[机证]` `d_fb ≤ 1 ⇒ 4th-deg DetPolyRAM`), and `DirectWsemSubadditivePotential.lean` (`[实测]` ladder-compressed `W_sem^FG ≤ 7` vs `BFLW` `17→38→77`).
    - **Online `O(log |D|)` Compression (`U4` Closed) & Complete 7-Layer Hardware Separation / Lower-Bound Hierarchy**: `LogDHeightCompressedGrammar.lean`, `TopTreeOlogDGrammarConcat.lean` (2-hole `Context2SLP` breaking 4th-power-free `Fibonacci_1000` `998→14` & cube-free `ThueMorse_1000` `1000→13`), `OnlineMatrixSLPConcatPotential.lean` (100% deterministic online incremental `MatrixSLP` closing `U4` & `O(log |D|)` 4-component potential), `TightSubLogAndTwoSidedDisjLB.lean` (**from-scratch zero-Mathlib `Nat` proof of Razborov (1992) two-sided-error `R_{1/3}(DISJ_k) = Ω(k)`** + Monte Carlo shared-pointer probe bound $\Omega(k/\log N)$), `UTLCInfoPerStepDichotomy.lean`, `Layered2DSLPOnlineEvalLB.lean` (batched `Q`-query $\Omega(Qk/\log N)$ + **`PerNodeMemo ⊊_{Ω(√u/log u)} W1`**), `OrbitJumpSubDAGNearLinear.lean`, `OneHoleContextTopTreeEval.lean`, `LiftHomomorphic2DSLPTransducer.lean`, `DyadicSubtreeEndoTransducer.lean`, `SymbolicBitEvalAltS1Collapse.lean` (`527.1×` eval speedup on mixed-polarity ladders + `+38` shift self-repetition anatomy of `AltS1`), `AltS1ScheduleAndW1Hardness.lean` (`[证伪]` schedule artifact on `AltS1`; $d$-dim `PerNodeMemo` $\Omega(u^{1+1/d})$), and `GlobalUTLCComplexityTightGap.lean` (4-way `DetPolyRAM` matrix + 7-layer model separation + **`W2-Pure ⊥ PerNodeMemo` incomparability** + 3-frontier `Prop` reduction).
    - **Live Upstream `s8s10-bookkeeping` Breakthroughs (`13` new live bridges, `+185,541` lines)**:
      - **Global `∀t` `O1` Church-Rosser Confluence & Schedule Independence**: `UpstreamO1O4GlobalCommConfluence.lean` proves unconditional `k`-vs-`m` Church-Rosser confluence, schedule independence, and uniform termination under `FrontCopyFanHistory.compareRequests` for **ALL closed UTLC terms `∀t` and ALL placements `∀A`**!
      - **Unconditional `O4` General Duplicating Head & Under-$\lambda$ Expansion**: `UpstreamO1O4NonIdCommClosure.lean`, `UpstreamO4GeneralExpansionBridge.lean`, and `UpstreamO4GeneralDupExpansion.lean` prove unrestricted `head_beta_expansion_o4` for arbitrary `M.Scoped 1 × N.Closed` (with arbitrary nested `.dupNeg` sharing trees) and arbitrary-depth $\lambda x_1 \dots \lambda x_e$ under-$\lambda$ $\beta$-expansion.
      - **Unconditional `O2/O3` Stack-Indexed / Self-Nested $\beta$ & Static Net Invariant**: `UpstreamO2O3StackIndexedBeta.lean`, `UpstreamO2O3UnbalancedStackBeta.lean`, `UpstreamO2O3ArgSelfNestedBeta.lean` (`argAway = false`), and `UpstreamO2O3GlobalInvariantBridge.lean` (`bodyAway = false` + unbounded `StaticStackSafeNet` closing 3 infinite families with zero `decide`).
      - **7-Pillar End-to-End Upstream Contract (`O1+O2+O3+O4+B2(4,6,21)+B3(10/10)+B5-W2 NearLinearRAM c=1`)**: `UpstreamPolMixOracleBisim.lean`, `UpstreamPolMixCompressedRAM.lean` (RLE `StackArena` upgrading dynamic `POL_MIX` unconditionally to **`NearLinearRAM (C=22800, c=1)`**), `UpstreamPolMixUniversalBisim.lean` (`∀k : Nat` arbitrary-generation `Omega` bisimulation), `UpstreamO1O2O3UnifiedContract.lean`, and `UpstreamPolMixGeneralBisim.lean` (all 12 rules with coexisting `.dupPos` `DelimiterBalancedPolMix` + full 7-pillar closure on `omegaTower`, `3n/6n COMM`, and `∀k Omega`).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.5.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `27/27` tests PASS `[已证]`/`[实测]`)**:
  - Preserves all 10 GPU/ASIC POD struct widths bit-for-bit (`L0Slot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`, `IOMsg=32B`), `0` runtime heap growth, `0` leaks across all 28 preallocated slab/ring/table capacities.
  - Combines `v0.4.0` (`32B` `L0BkSlot` `base_pt_idx` + 1-cycle `head64`, flat-slab `CtlOrbitTable` + bidirectional `ZEntry`, mirror-aware folder + 2-way lock-free `CtlCancelTable`) with `v0.5.0`'s three Sprint 31–33 upgrades: **`O(1)` leading-`0` affine skip** packed inside existing `64B` `L1RopeSlot`, preallocated flat-slab Myers skew-binary **`LeftSpineJump`** (`≤ 24` hops on 4th-power-free `Fibonacci_500`), and 4-bucket **`SchedPolicy::BetaFirst`**.
  - **Measured gains**: `tests_eal` (`532/532`, `0` L1 allocs, `4.78 / 1.82 ms` quiet `v0.4.0`, `v0.5.0` faster same-session), `tests` (`1,197/1,197`, **`651.56M` L1 steps**: `-4.19%` vs `v0.4.0`, `-17.3%` vs `v0.3.0`), `uni.blc` Tower-2 (`50/50`, **`333.07M` L1 steps**: `-5.02%` vs `v0.4.0`, `-48.1%` vs `v0.3.0`), `Comm4_Sq(3)` 4T **`2.26×`** faster same-session under `BetaFirst` (`peak_l0` `2.37×↓`), `SqAltF0F1(6)` 4T **`1.26×`** faster same-session (`-10.1%` L1), `DoubleConj_m(8)` sub-10ms (`9.45 ms` quiet `v0.4.0`; `v0.5.0 BetaFirst` `-9.7%` L1 & `1.36×` faster same-session, `lcpC ~ m^{2.10}`), `AltB68B0101_S1(8..16)` `-3.5%` to `-16.8%` L1 (`13,986` left-spine hops saved at `m=16`), `Omega(200k)` strict $O(1)$ (`peak_l0=12, peak_ropes=18, peak_bits=2, peak_ze=0`). See [docs/in4in_gpu_slab_v05_report.md](./docs/in4in_gpu_slab_v05_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.3` (`engines/in4in_cuda_v03`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` POD `static_assert` `[实测-GPU]`)**:
  - Backports `L0BkSlot.w[5]` `base_pt_idx` + `head64`, device-side flat-slab 2-way seqlock `CtlOrbitTable` + `CtlCancelTable`, and SM 8.9 native PTX `ld.acquire.gpu` / `st.release.gpu` L2-coherent atomics.
  - Real NVIDIA RTX 4080 silicon: batched `Omega(65,536×1,000)` **`1.758 GIPS` / `788.1 GB/s`** (`+10.1%` vs `v0.2`, `100%` coalescing), `tests_eal(65,536)` `532/532` exact BLC parity, `C2 C2 → C4` **`0.95 ms` (`84.2×` speedup, `IO=0`)**, **`DoubleConj_m(4..8)` 100% on-GPU zero-host-roundtrip (`m=8` `461.2 ms`, exact `C8` NF, `lcpC ~ m^{2.15}`)**, **`34/34` non-EAL full-device benchmarks 100% bit-for-bit parity & `0` leaks** (`Omega(100k)` `IO=0`, `ze=0`, `peak_ropes` `83.8×↓`). See [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md).
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`, `[实测]`/`[已证]`)**:
  - `6/6` `.spv` binaries verified under `spirv-val --target-env vulkan1.3`, live RTX 4080 Vulkan **`1.8004 GIPS`** on batched `Omega(16k×1k)`, plus 5-module (`1,672`-line) IEEE 1800-2017 SystemVerilog RTL + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `DoubleConj_m(8)` (`C8` NF) | `AltB68B0101_S1(14)` | `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.5.0`, `0 unsafe`)** | **`0` L1 allocs** (`4.78`/`1.82 ms` quiet `v0.4`) | **`1,197/1,197`** (`651.6M` L1, `-17.3%` vs `v0.3`) | **`50 / 50`** (`333.1M` L1, `-48.1%` vs `v0.3`) | **4T `BetaFirst` `2.26×` vs `v0.4`** (`peak_l0 2.37×↓`) | **`-9.7%` L1 / `1.36×` vs `v0.4`** (`9.45 ms` quiet `v0.4`) | **`-3.7%` L1 (`7,892` hops saved)** (`47.6 ms` quiet `v0.4`) | `200k`: **`18` Rope / `2` Bit / `0` ZE** (`0` leaks) |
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
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.5.0 (27/27 tests, 0 deps)
│   ├── in4in_cuda_v03/                        # Full-device zero-host-roundtrip RTX 4080 CUDA IN4IN-HW v0.3 (SM 8.9, 1.758 GIPS)
│   ├── in4in_cuda_v02/                        # Earlier RTX 4080 CUDA IN4IN-HW v0.2 baseline (1.596 GIPS)
│   ├── in4in_vulkan_spirv_rtl/                # Portable Vulkan 1.3 SPIR-V shaders + IEEE 1800-2017 SystemVerilog RTL + cycle sim
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.8 (Rope-Cert + RepMod + Deque, 26/26 tests)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 127 unified zero-sorry Lean 4.24.0 modules (415,105 lines, 9,715 pub / 13,050 tot)
│       ├── verify_all_127.ps1                 # Windows one-command offline verifier (105 standalone + 22 upstream bridges)
│       ├── verify_all_127.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Sprint 19–34 syntheses & hardware reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.5.0 (27/27 tests, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 127 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `105` modules are 100% standalone (`Init`/`Std`-only); `22` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (105 standalone; add -UpstreamS8S10Lib <path> for all 127/127)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_127.ps1
```
```bash
# Linux / macOS (105 standalone; set S8S10_UPSTREAM_LIB=<path> for all 127/127)
bash ./formalization/lean4/verify_all_127.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Reduced to 3 Pure `Prop` Obligations in `GlobalUTLCComplexityTightGap.lean`)

1. **Frontier A — Unconditional Full-UTLC `DetPolyRAM(n+u)` (4-Way Mutually-Exclusive Closure Matrix Ready)**: Proving **any single one** of four sharp topological/combinatorial invariants directly from closed UTLC reachability immediately closes `FullUTLC_DetPolyRAM` (or `DetQuasiPolyRAM` if relaxed to $O(\log\log u)$): (i) GAL92 0-level bilateral LIFO `levelInversions = O(1)` (`34A`), (ii) `fifo` canonical-schedule `d_align = O(1)` (`34B`, `260/260` unbroken), (iii) Girard linear-logic `R_zz = 0 & R_ca ≤ 1` (`34C`, `532/532` unbroken), or (iv) ladder-compressed `W_sem^FG` / `r_rc^FG` (`34D`, `23/23 ≤ 7`).
2. **Frontier B — Deterministic Near-Linear Conjecture A (`Gap U3` on `AltB68B0101_S1`)**: With `Gap U4` unconditionally closed online by `OnlineMatrixSLPConcatPotential.lean` (`33E`), the sole remaining barrier is breaking `AltB68B0101_S1(m)`'s $\Theta(u^{3/2})$ wall (e.g., via grammar/shift-DAG compressed `(P_SLP, Q_SLP)` exploiting `34F`'s `+38` shift self-repetition) — or proving a genuine closed-UTLC `W1/W2-IO` super-linear lower bound.
3. **Frontier C — Universal `∀t` Upstream `s8s10-bookkeeping` Closure**: With global `∀t` `O1` Church-Rosser confluence (`32H`), unrestricted `M.Scoped 1 × N.Closed` head & under-$\lambda$ `O4` (`34I`), static `StaticStackSafeNet` (`34H`), and 12-rule `DelimiterBalancedPolMix` (`34J`) closed, the final upstream step is lifting `StaticStackSafeNet` and `POL_MIX` bisimulation universally over all reachable closed-UTLC nets.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
