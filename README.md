# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.7)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses (Sprints 31–39):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 37](./docs/sprint37_16track_dual_summit_synthesis.md) · [Sprint 38](./docs/sprint38_8track_boss_kill_synthesis.md) · **[Sprint 39 (6-Track Paradigm Shift Synthesis)](./docs/sprint39_6track_paradigm_shift_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.7 — Sprint 39: 202/202 Zero-`sorry` Lean Modules, Historic 0-Axiom Refutation of `StCAS_piece ≤ 1` + `M6`-Free Quintic `DetPolyRAM` Rescue, & 5-Fold `AltS1` Invariance Confirmation)

- **Unified 202-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`202` modules / `732,424` lines / `18,913` public theorems + `5,479` private = `24,392` total theorems**, `Init`/`Std`-only (**`173` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **6 New Machine-Checked Standalone Modules in v4.7 (Sprint 39: `+5,271` lines, `+200` pub / `+18` priv = `+218` total theorems; honest 0/1 Boss-kill verdict — neither Boss 1 nor Boss 2 unconditionally killed, so Minor `+0.1`)**:
    - **Boss 1 Historic Refutation & Quintic `DetPolyRAM` Rescue (`39D–39F`)**:
      - **`ProofCommutatorBirthAlignment.lean` (`39F`)**: Kernel-level **0-axiom `[证伪]` of `StCAS_piece ≤ 1`** via 33-node, `lamDepth = 3`, 27-step closed UTLC term **`App_C1_SZ3`** (`StCAS_piece = 2`, `margin = +1`, `P_max = 8`; `9` families hit `2`, `0` hit `≥ 3`), ending the `StCAS_piece ≤ 1` route; immediately rescues Boss 1 via an **`M6`-free Generalized `B`-tier monotone potential** (`GenPhiOK B`: `2^(stcas - 1) ≤ span ≤ B`), unconditionally preserved across all 25 S8S10 rules and giving `2^StCAS ≤ 2·B`, so `B = max 1 (lamDepth t)` + `OpenObligation_UTLC_GenBirthPotentialAlignment` directly yields **Full-UTLC Quintic `DetPolyRAM (deg 5)`**.
      - **`ProofLogSelfSharingQuasiPoly.lean` (`39E`)**: Machine-proves that among all 25 S8S10 rules, **uniquely `beta` reverses canonical `POS→NEG` orientation** (`theorem_only_beta_reverses_canonical_orientation`); `35/35` `both_ab0` shared-copy reconvergences mirror-cancel and `0/520` `dup_ann` cross-loops carry non-id `ab=(0,0)` commutators, narrowing `FullUTLC_DetQuasiPolyRAM` + closing slit `L1` to **`OpenFrontier_ClosedUTLC_LogBoundedEvenFeedback`**.
      - **`ProofNoCaseANonIdAb0Beta.lean` (`39D`)**: `0` `caseA` counterexamples vs `433+` `caseB` across `1,400+` closed UTLC runs; machine-proves universal `open0` `caseB` preservation (`evalF ([.openB b 0] ++ liftedBetaOutputGAL bExit gAb) origin = evalF gAb origin`) and kernel-level **`[证伪]`** of any `a0 = 0`-only proof route (`SELF_SUB I` with `ab=(0,+1)` triggers `caseA`, proving `a1 = 0` must be used).
    - **Boss 2 Five-Fold `AltS1` Invariance Confirmation & New Speedup Records (`39A–39C`)**:
      - **`GlobalDAGReassocBreaker.lean` (`39A`)**: `ReAssoc39` sets new records on **`AltRec(2..5)` (`3.54–4.55×` vs `OJ31`, `1.65–2.24×` vs `ORLC38`)** and controlled conjugated-shift 2D SLP (**`16.83×` linear collapse**); honestly falsifies global DAG reassociation on `AltS1` with **4 machine-checked obstructions** (zero free-group cancellation, non-decomposable twisted conjugation `x·K ≠ id`, zero-slot shift blocking `lo(A_t)=0`, associativity leaf invariance).
      - **`MeetInMiddlePairDualization.lean` (`39B`)**: `DualEnd39` sets new records on **`DoubleConj(5)` (`9.63×` vs `OJ31`, `0.59 ops/u`)** and asymmetric-seam 2D SLP (**`27.42×` linear collapse**); honestly falsifies meet-in-the-middle on `AltS1` (symmetric bilateral explosion of `L_t(pA)` and `R_t⁻¹(pB)` to tens of millions of bits).
      - **`AltS1ScheduleInvarianceAudit.lean` (`39C`)**: Machine-checked + empirical proof of **100% schedule invariance** of `AltS1` across all 6 schedules (identical `u`, identical `max |pB| = 485,216,995,745`, constant third difference `Δ³ = 80`), confirming `AltS1`'s $\Theta(u^{3/2})$ is a 5-fold invariant litmus test for Conjecture A.
  - **Foundation from v4.2–v4.6 (Sprints 31–38, `196` modules preserved byte-for-byte)**: includes Sprint 38 (`38A` 0-axiom per-wire barrier & 2-bit Kirchhoff potential, `38B` `termMRef` refutation, `38C` $O(\log u)$ `DetQuasiPolyRAM`, `38E` `ORLC38` `3.45–8.26×` / `17.5×` beta / `35.1×` `sh=0` loop + in-support exp barrier, `38G` `11,783` zero-KR `MatrixSLP` equal, `38H` `UTLC-CG2`), upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27) (`AllLAPPGrandSlam`, `MixedPlacementMaskRead`, `PlacementTrichotomy`), 2-hole `MatrixSLP` breaking Gap U4 (`37J`), coset Schreier graph Følner amenability (`37M`), `PAPER_B_BLUEPRINT.md` (`37O`), unconditional `allLAPP` `O1–O4` + physical machine grand slam (`36K`), constructive `T5` refutation & `maskRead` repair (`36I`), unconditional `R_cm = 0` (`36B`/`36M`), `Stab_F(1) ≅ F × F` (`36O`), zero-Mathlib `Nat` Razborov (1992) `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean` (`35X`).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.7.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `36/36` tests PASS `[已证]`/`[实测]`)**:
  - Preserves all 10 GPU/ASIC POD struct widths bit-for-bit (`L0Slot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`, `IOMsg=32B`), `0` runtime heap growth, `0` leaks across all 32 preallocated slab/ring/table capacities (`60/60` benchmarks).
  - Integrates both Sprint 36 `AltS1` breakthroughs at `0` extra POD bytes: **`36G` exact `BetaQuery` half-space dualization** (`(U·V)(o) ≤ o ↔ U(o) ≤ V⁻¹(o)`, lock-free `CtlBetaThreshTable` + `CtlRevBasePtTable`, giant-DAG guarded) and **`36E` prefix-guarded online local-`id` forwarding** (`CtlLocalIdForwardTable` + `O(1)` sub-slot `lead0` stripping + `head64` fast paths).
  - **Measured gains (`v0.7.0` vs `v0.6.0` / `v0.5.0`)**: **`tests` (`1,197/1,197`, `0` timeouts in `13.24 s`, `372.55M` L1 steps: `-4.56%` vs `v0.6.0`, `-42.8%` vs `v0.5.0`)**, `tests_eal` (`532/532`, `0` L1 allocs, `1.65 ms` 4T), `uni.blc` Tower-2 (`50/50`, `12.75 s`), `AltB68B0101_S1(4..16)` OLS `1.6877 → 1.6502` (`0` false LCP triggers), `FC20_4step` (`-1.38%` L1), `DoubleConj_m(6..8)` (`-0.68%` to `-1.08%` L1), `Omega(200k)` strict $O(1)$ (`191.9 ms`, `0` leaks). See [docs/in4in_gpu_slab_v07_report.md](./docs/in4in_gpu_slab_v07_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.3` (`engines/in4in_cuda_v03`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` POD `static_assert` `[实测-GPU]`)**:
  - Real NVIDIA RTX 4080 silicon: batched `Omega(65,536×1,000)` **`1.758 GIPS` / `788.1 GB/s`** (`+10.1%` vs `v0.2`, `100%` coalescing), `tests_eal(65,536)` `532/532` exact BLC parity, `C2 C2 → C4` **`0.95 ms` (`84.2×` speedup, `IO=0`)**, **`DoubleConj_m(4..8)` 100% on-GPU zero-host-roundtrip (`m=8` `461.2 ms`, exact `C8` NF, `lcpC ~ m^{2.15}`)**, **`34/34` non-EAL full-device benchmarks 100% bit-for-bit parity & `0` leaks** (`Omega(100k)` `IO=0`, `ze=0`, `peak_ropes` `83.8×↓`). See [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md).
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`, `[实测]`/`[已证]`)**:
  - `6/6` `.spv` binaries verified under `spirv-val --target-env vulkan1.3`, live RTX 4080 Vulkan **`1.8004 GIPS`** on batched `Omega(16k×1k)`, plus 5-module (`1,672`-line) IEEE 1800-2017 SystemVerilog RTL + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `DoubleConj_m(8)` (`C8` NF) | `AltB68B0101_S1(14)` | `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.7.0`, `0 unsafe`)** | **`0` L1 allocs** (`4.91` / `1.65 ms`) | **`1,197/1,197`** (`372.6M` L1, **`-42.8%`** vs `v0.5`, **`13.24 s`** `0` TO) | **`50 / 50`** (`12.75 s`) | **`985.6 ms`** 4T BF (`-0.66%` L1 vs `v0.6`) | **`12.4 ms`** (`-0.68%` L1, `0` leaks) | **`52.7 ms`** (`0` false trig, OLS `1.650`) | `200k`: **`191.9 ms`** (`0` leaks) |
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
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.7.0 (36/36 tests, 0 deps)
│   ├── in4in_cuda_v03/                        # Full-device zero-host-roundtrip RTX 4080 CUDA IN4IN-HW v0.3 (SM 8.9, 1.758 GIPS)
│   ├── in4in_cuda_v02/                        # Earlier RTX 4080 CUDA IN4IN-HW v0.2 baseline (1.596 GIPS)
│   ├── in4in_vulkan_spirv_rtl/                # Portable Vulkan 1.3 SPIR-V shaders + IEEE 1800-2017 SystemVerilog RTL + cycle sim
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.8 (Rope-Cert + RepMod + Deque, 26/26 tests)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 202 unified zero-sorry Lean 4.24.0 modules (732,424 lines, 18,913 pub / 24,392 tot)
│       ├── verify_all_202.ps1                 # Windows one-command offline verifier (173 standalone + 29 upstream bridges)
│       ├── verify_all_202.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint 19–39 syntheses & reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.7.0 (36/36 tests, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release --test verification -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 202 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `173` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (173 standalone; add -UpstreamS8S10Lib <path> for all 202/202)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_202.ps1
```
```bash
# Linux / macOS (173 standalone; set S8S10_UPSTREAM_LIB=<path> for all 202/202)
bash ./formalization/lean4/verify_all_202.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 39)

With Sprint 39's 0-axiom closed-UTLC refutation of `StCAS_piece ≤ 1` (`App_C1_SZ3`) + `M6`-free Generalized `B`-tier quintic `DetPolyRAM` rescue (`39F`), unique `beta` orientation reversal (`39E`), `open0` `caseB` preservation + `SELF_SUB I` refutation of `a0=0`-only routes (`39D`), and 5-fold confirmation of `AltS1`'s schedule/MIM/reassociation invariance (`39A–39C`), the remaining open frontier is narrowed to **2 surgical atomic targets**:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)`**: `StCAS_piece ≤ 1` is refuted (`39F` `App_C1_SZ3`), but the `M6`-free Generalized `B`-tier potential (`GenPhiOK B`) rescues **Quintic `DetPolyRAM (deg 5)`** via **`OpenObligation_UTLC_GenBirthPotentialAlignment`** (`39F`); alternatively, `39D`'s `Open_LiftedS8S10_NoCaseA_NonIdAb0Beta` (using `a1 = 0`) yields 6th-degree `DetPolyRAM`, and `39E`'s **`OpenFrontier_ClosedUTLC_LogBoundedEvenFeedback`** suffices for `FullUTLC_DetQuasiPolyRAM` & closing slit `L1`.
2. **Boss 2 — Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` & Full UTLC)**: `AltS1`'s $\Theta(u^{3/2})$ has survived 5 independent algorithmic paradigms (local compression, cylinder trees, all 6 schedules, meet-in-the-middle `DualEnd39`, and global DAG reassociation `ReAssoc39` with 4 machine-checked obstructions), making `AltS1` the prime litmus test (and candidate $\Omega(u^{3/2})$ lower-bound witness in restricted online evaluation models) for Conjecture A alongside `38H`'s **`UTLC-CG2`**.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
