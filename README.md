# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.5)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses (Sprints 31–37):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · **[Sprint 37 (16-Track Dual-Summit Synthesis)](./docs/sprint37_16track_dual_summit_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.5 — Sprint 37: Upstream PR #27, 188/188 Zero-`sorry` Lean Modules, Dual-Summit Refinements & `PAPER_B_BLUEPRINT.md`, and `in4in_gpu_slab_rs v0.7.0`)

- **Upstream `s8s10-bookkeeping` Clean Revision & PR #27 (`[机证]`)**:
  - Submitted [Flatency/interaction_nets_s8s10_bookkeeping_proposition#27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27) adding 3 upstream modules (`47,246` lines, `1,163` theorems: `AllLAPPGrandSlam.lean`, `MixedPlacementMaskRead.lean`, `PlacementTrichotomy.lean`), passing 100% of upstream CI gates (`lake --wfail build S8S10`, `verify.py audit`, `verify.py full`).
- **Unified 188-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`188` modules / `719,503` lines / `18,434` public theorems + `5,455` private = `23,889` total theorems**, `Init`/`Std`-only (**`159` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **14 New Machine-Checked Standalone Modules in v4.5 (Sprint 37: `+28,772` lines, `+1,205` pub / `+1,237` total theorems)**:
    - **Summit Gem 1 Attack & Mine-Clearing (`37A–37F`)**:
      - **`OpenS8S10PathLegalityAttack.lean` (`37A`)**: Constructively `[证伪]` naive edge-level `Open_S8S10_PathLegality` via 2-step linear term `termMLin`, and refines it to the semantically guarded atomic lemma **`Open_LiftedS8S10_NonIdCrossBoxImpossibility`** (`0` violations across 20 adversarial checks; still implies unconditional 6th-degree `DetPolyRAM`).
      - **`PolarizedLambdaBoxTopology.lean` (`37B`)** & **`StCASPieceAdversarialBreaker.lean` (`37D`)**: Proves bipartite polarity + Kirchhoff + non-negative static box-depth window `[0, lamDepth(t)]` + odd-$\beta$ drift invariance across all 25 S8S10 rules; **`StCAS_piece ≤ 1` survives `2,635 / 2,635` adversarial runs** (6 schedules × 7 extreme families including `Y/Θ/Z/Ack(3,2)/uni.blc`), revealing 100% directional collapse (`64.45%` exact inverse cancellation + `35.55%` collinear `PA2 ∘ PA1` merge; S8S10 polarity/box-depth never generates the `StCAS = 2` reverse order `PA1 ∘ PA2`).
      - **`BohmApproximantCopyRankStCAS.lean` (`37C`)**: Proves exact `r_min(Ω_u) = u - 2 = Θ(u)` and infinite linear separation `r_min = Θ(u)` vs `StCAS_piece = 1` on strongly normalizing `Omega_SN(k)`, permanently ruling out non-recursive Böhm multi-type shortcuts.
      - **`BreakpointSupportIntervalAlgebra.lean` (`37E`)** & **`BFLWCopyTaxAndLowerBoundDuality.lean` (`37F`)**: Certifies $O(1)$ exact dyadic support interval algebra `SuppBox` (`[lo_dy, hi_dy)`) + `RopeExpr.stripCore` cascade collapse, and proves exact ternary duality `HasExpCopyTax ⇒ DetQuasiPolyRAM ∧ ¬Slit_L1` (every super-polylog dynamic cell-probe lower bound collapses back to narrow slit `L1`).
    - **Summit Gem 2, Gap U4 Breakthrough & Pure-$F^+$ Bridge (`37G, 37I–37L`)**:
      - **`DyadPrefixOnlineBreaker.lean` (`37G`)**, **`DyadPrefixPotentialConjectureA.lean` (`37I`)** & **`ActiveCoreRedTeamBreaker.lean` (`37K`)**: Certifies 4-component deterministic Word-RAM potential $T_{\mathrm{RAM}} = O((n+u+Q_{\mathrm{active\_core}}+Q_{\mathrm{dual}})\log N)$, confirms `Q_active_core = O(u)` across 12 adversarial UTLC families (`37/37` runs, `max Q/|V| = 1.650`, tree-level stripping captures `>97.9%`), collapses controlled 2D sub-slot wrapper SLPs to exact linear `OLS = 0.832` (`12.18×` speedup), and surgically isolates the last 3 residual causes of `AltS1` `PairQuery` (deep `sh = 0` loop cancellation blindness, right-wrapper input guard tightening, and periodic `1`-runs near $2.25 - 2^{-t}$).
      - **`OnlineContextSLPU4Height.lean` (`37J`)**: `[证伪]` 1-hole `Context-SLP`/Top-Tree on 4-power-free reconvergent DAGs (`5.27–7.82 log₂|D|` real UTLC blowup), unconditionally proves **2-hole/$k$-hole `MatrixSLP` breaks Gap U4** (`Fib(500): 499 → 16`, `TM(100): 100 → 10`, real UTLC flattened to `1.49–3.11 log₂|D|`), and proves 100% Fermat-LCM collision failure for randomized $w = \Theta(\log N)$ Karp–Rabin.
      - **`PureFPlusReferenceOracleBridge.lean` (`37L`)**: Proves `pureFPlusOracle_eq_refOracle` + 26-rule preservation with kernel-level `0`-mismatch verification across all `36J` `CompPolMixMachine` counterexamples, `36I` `T5`, and `36L` `mixedArgGate`.
    - **Deep Group Geometry, Dynamic Information Theory & Dual-Paper Architecture (`37M–37O`)**:
      - **`ThompsonFGroupGeometryBK.lean` (`37M`, `4,602` lines / `194` theorems)**: Unconditionally proves the coset Schreier graph $\Gamma(F, \mathrm{Stab}_F(1)) \simeq \mathrm{Dyad}_{>0}$ is **Følner amenable** (despite exponential growth $\ge 2^n$), decoupling any non-amenability of $F$ into the $\mathrm{Stab}_F(1)$ fiber.
      - **`MyhillNerodeDynamicBKEntropy.lean` (`37N`)** & **`Sprint37DualSummitMaster.lean` (`37O`)**: Unifies `36O`'s `projR` with `36E`'s local-`id` stripping as sound coarsenings of the Myhill–Nerode dynamic quotient $\mathcal{H}/{\sim_{G,e}}$, proves exact BLC trace Kolmogorov bound $K(\mathrm{trace}) \le |t|_{\mathrm{BLC}} + O(\log u)$, and certifies the clean Paper A / Paper B decoupling ([PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md)).
  - **Foundation from v4.2–v4.4 (Sprints 31–36, `174` modules preserved byte-for-byte)**: includes unconditional `allLAPP` `O1–O4` + physical machine grand slam (`36K`), constructive `T5` refutation & `maskRead` repair (`36I`), Placement Trichotomy (`36L`), unconditional `R_cm = 0` (`36B`/`36M`), `Stab_F(1) ≅ F × F` (`36O`), zero-Mathlib `Nat` Razborov (1992) two-sided-error `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean` (`35X`).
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
│       ├── lean_pkg/                          # 188 unified zero-sorry Lean 4.24.0 modules (719,503 lines, 18,434 pub / 23,889 tot)
│       ├── verify_all_188.ps1                 # Windows one-command offline verifier (159 standalone + 29 upstream bridges)
│       ├── verify_all_188.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint 19–37 syntheses & reports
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

### 2. Verify All 188 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `159` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (159 standalone; add -UpstreamS8S10Lib <path> for all 188/188)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_188.ps1
```
```bash
# Linux / macOS (159 standalone; set S8S10_UPSTREAM_LIB=<path> for all 188/188)
bash ./formalization/lean4/verify_all_188.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in `Sprint37DualSummitMaster.lean`)

With upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27) closing `allLAPP` `O1–O4` + `T5`/`maskRead` + Placement Trichotomy in upstream CI, **`37C`** ruling out non-recursive Böhm multi-type shortcuts, **`37J`** breaking Gap U4 via 2-hole `MatrixSLP`, and **`37M`** proving coset Schreier graph Følner amenability, the remaining open frontier is sharpened to **2 surgical atomic targets**:

1. **Summit Gem 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)`**: `StCAS_piece ≤ 1` survived **`2,635 / 2,635`** adversarial closed-UTLC runs (`37D`), with 100% of balanced merges collapsing via exact inverse cancellation (`64.45%`) or collinear `PA2 ∘ PA1` merge (`35.55%`). The sole remaining atomic obligation is proving S8S10's polarity/box-depth orientation forbids reverse-order `PA1 ∘ PA2` (equivalently `37A`'s semantically guarded **`Open_LiftedS8S10_NonIdCrossBoxImpossibility`**).
2. **Summit Gem 2 — Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` & Full UTLC)**: `Q_active_core = O(u)` survived `37/37` adversarial runs across 12 UTLC families (`37K`) and `37I` proved $T_{\mathrm{RAM}} = O((n+u+Q_{\mathrm{active\_core}}+Q_{\mathrm{dual}})\log N)$. Closing `AltS1` to $\widetilde{O}(u)$ reduces to the 3 residual causes pinpointed by `37G` (mod-2 `1`-run compression completing `PK_Z2Z` + internal cancellation support tightening for deep `sh = 0` stabilizer loops $U_t = L_t \cdot R_t$).

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
