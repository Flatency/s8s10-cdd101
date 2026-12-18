# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.12)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses (Sprints 31–42):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 37](./docs/sprint37_16track_dual_summit_synthesis.md) · [Sprint 38](./docs/sprint38_8track_boss_kill_synthesis.md) · [Sprint 39](./docs/sprint39_6track_paradigm_shift_synthesis.md) · [Sprint 40](./docs/sprint40_6track_boss1_and_lowerbound_fortress_synthesis.md) · [Sprint 41](./docs/sprint41_6track_boss1_siege_synthesis.md) · **[Sprint 42 (6-Track Pure-Semantic Boss-1 Synthesis)](./docs/sprint42_6track_semantic_boss1_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.12 — Sprint 44: 232/232 Zero-`sorry` Lean Modules / 26,151 Theorems, `0/2,350+` `ConjSh=0, SqFF=0, SemStCAS<=2` Red-Team Survival, `PAHomeo` `B`-Subadditivity Diamond-Depth Hierarchy, `BFLW_QBF` vs UTLC Polarity Obstruction, `P_slp` Disjoint-vs-Overlap Separation, & 25-Rule Provenance Localization)

- **Unified 232-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`232` modules / `776,393` lines / `20,667` public theorems + `5,498` private = `26,165` total theorems**, `Init`/`Std`-only (**`203` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **6 New Machine-Checked Standalone Modules in v4.12 (Sprint 44: `+9,210` lines, `+298` pub / `+0` priv = `+298` total theorems; Boss-1 not unconditionally closed so Minor `+0.1`)**:
    - **Laser Red-Team Survival & 25-Rule `SqFF = 0` Non-Self-Squaring (`44A` + `44B`, `[机证]` + `[实测]`)**:
      - **`ConjShSqFFLaserFalsifier.lean` (`44A`, `506` lines, `22` theorems)**: Across **`2,350+` closed-UTLC red-team runs** and **`15,086` `V_amp` reconvergences**, **`0/2,350+` breakers** occur for `ConjSh = 0`, `SqFF = 0`, and `SemStCAS ≤ 2`, with kernel-checked witnesses separating closed UTLC from `BFLW_QBF`.
      - **`S8S10NoFFSelfSquaring.lean` (`44B`, `792` lines, `24` theorems)**: Machine-proves 25-rule S8S10 structural immunity against `[F, F]` self-squaring (`SqFF = 0`) and isolates the exact algebraic conditions required for commutator self-composition.
    - **`BFLW_QBF` Polarity Obstruction & `PAHomeo` `B`-Subadditivity Diamond-Depth Hierarchy (`44C` + `44D`)**:
      - **`ConjShPolarityObstruction.lean` (`44C`, `1,306` lines, `43` theorems)**: Formalizes the polarity obstruction behind `BFLW_QBF`'s **90.2% interior-disjoint conjugate-doubling** vs **`0/66` closed UTLC**, proving why balanced polarity-preserving closed-UTLC nets block interior-disjoint conjugate sharing.
      - **`SemanticDiamondDepthHierarchy.lean` (`44D`, `2,277` lines, `82` theorems)**: Proves concrete `PAHomeo` breakpoint-count **`B`-subadditivity** (`B(f ∘ g) ≤ B(f) + B(g)`), yielding the sharp semantic diamond-depth hierarchy: **`DiamondDepth = O(log u) ⇒ DetPolyRAM`** and **`d_conj = O(log u) ⇒ DetQuasiPolyRAM`**.
    - **`P_slp` Disjoint-vs-Overlap Separation & Concrete 25-Rule Provenance Localization (`44E` + `44F`)**:
      - **`PSlpCompositionLawProof.lean` (`44E`, `948` lines, `27` theorems)**: Machine-proves the exact **`P_slp` disjoint-vs-overlap composition separation** — additive/near-additive compression under disjoint supports vs super-additive growth under overlapping conjugate supports.
      - **`ClosedUTLCProvenanceBridge.lean` (`44F`, `3,381` lines, `100` theorems)**: Wires concrete 25-rule S8S10 box-provenance localization into the closed-UTLC semantic bridge, pinpointing the exact rule transitions that can introduce conjugate sharing or diamond depth.
  - **Foundation from v4.2–v4.11 (Sprints 31–43, `226` modules, strengthened by PR #1–#4)**: includes Sprint 43 (`43A` `osc_ff = 2, 3` refutation vs `SemStCAS ≤ 2` `0/1,371`; `43D` unconditional `G_amp(D / ≡_F)` acyclicity + `ConjSh` watershed `0/25` UTLC vs `11, 31, 51` `BFLW_QBF` + PR #1 `PieceEnvelope.linear` & `HalfOverlap ⇒ PieceEnvelope.quadratic`; `43B`/`43C` PR #3 separating `turns` from `osc`, documenting non-lossless headers, and proving lift-invariant `P ≤ anchored + 1 ≤ TV0 + 1`; `43E` hierarchical `PieceSLP` `P_slp ≤ 0.69u`; `43F` PR #2 `ProjectedMachine` conditional cost implications & `RawTraceRegression`), plus PR #4 (`prototypes/alts1_finite_state/`: family-specific online $O(n+t)$ finite-state fan & β decision prototype on `AltB68B0101_S1(m)` bypassing point evaluation), Sprint 42 (`42A` `557/557` closed-UTLC hunt vs `BFLW`, `42D` semantic-quotient `SemStCAS` collapsing `NestSZ3_d` to single element `g_8`, `42B` `20/25` `PAHomeo` non-amplifying rules, `42C` flat-1D `P_lad` falsification, `42E` Belk–Brown 1D vine vs bushy `BFLW`, `42F` 3-way trichotomy), Sprint 41 (`41E` `NestSZ3_d` & `Comm4_Sq` refuting 3/4 syntactic `Cat`-DAG proxies while `P_max = 8` stays constant, `41C` `dup_lam` Non-Backward-Transport immunity `0/3,648` on `dupPos.0`, `41F` concrete 25-rule S8S10-to-`PieceDAG` bridge, `41A/41B/41D`), Sprint 40 (completed Boss-2 $\Omega(u^{3/2})$ Lower-Bound Fortress: `40D` `Model_LocalPieceEval + BiDirMiM`, `40E` `Model_ReassocEval` + 7-tier strict separation, `40F` $d=2$ Pareto optimality; `40C` schedule-universal `B68_Flip` refutation of `NoCaseA_NonIdAb0Beta`; `40A` node-potential refutation; `40B` two-channel decomposition), Sprint 39 (`39F` 0-axiom `App_C1_SZ3` refutation of `StCAS_piece ≤ 1` + `M6`-free `GenPhiOK B` quintic rescue, `39E` unique `beta` orientation reversal, `39D` `open0` `caseB` preservation + `SELF_SUB I` refutation, `39A–39C` `ReAssoc39`/`DualEnd39` records & 100% `AltS1` schedule invariance), Sprint 38 (`38A` 0-axiom per-wire barrier & 2-bit Kirchhoff potential, `38B` `termMRef` refutation, `38C` $O(\log u)$ `DetQuasiPolyRAM`, `38E` `ORLC38` `3.45–8.26×` / `17.5×` beta / `35.1×` `sh=0` loop, `38G` `11,783` zero-KR `MatrixSLP` equal, `38H` `UTLC-CG2`), upstream [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27), 2-hole `MatrixSLP` (`37J`), Schreier Følner amenability (`37M`), `PAPER_B_BLUEPRINT.md` (`37O`), unconditional `allLAPP` `O1–O4` grand slam (`36K`), `T5` refutation (`36I`), unconditional `R_cm = 0` (`36B`/`36M`), `Stab_F(1) ≅ F × F` (`36O`), zero-Mathlib Razborov (1992) `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean` (`35X`).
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
│       ├── lean_pkg/                          # 232 unified zero-sorry Lean 4.24.0 modules (776,393 lines, 20,667 pub / 26,165 tot)
│       ├── verify_all_232.ps1                 # Windows one-command offline verifier (203 standalone + 29 upstream bridges)
│       ├── verify_all_232.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint 19–42 syntheses & reports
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

### 2. Verify All 232 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `203` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (203 standalone; add -UpstreamS8S10Lib <path> for all 232/232)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_232.ps1
```
```bash
# Linux / macOS (203 standalone; set S8S10_UPSTREAM_LIB=<path> for all 232/232)
bash ./formalization/lean4/verify_all_232.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 44)

With Sprint 44's red-team survival & structural localization (`44A`'s `0/2,350+` breakers for `ConjSh = 0, SqFF = 0, SemStCAS ≤ 2` across `15,086` `V_amp` reconvergences, `44B`'s 25-rule `SqFF = 0` non-self-squaring proof, `44C`'s polarity obstruction separating `BFLW_QBF` 90.2% interior-disjoint conjugate-doubling vs `0/66` closed UTLC, `44D`'s concrete `PAHomeo` `B`-subadditivity yielding `DiamondDepth = O(log u) ⇒ DetPolyRAM` & `d_conj = O(log u) ⇒ DetQuasiPolyRAM`, `44E`'s `P_slp` disjoint-vs-overlap separation, `44F`'s concrete 25-rule box-provenance localization, plus PR #1's `HalfOverlap ⇒ PieceEnvelope.quadratic` and PR #2's `ProjectedMachine` conditional cost framing), the remaining open frontier is narrowed to **2 surgical atomic targets**:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)`**: Establish a machine-checked step-inductive proof of either **semantic `DiamondDepth = O(log u)` / `d_conj = O(log u)` / `HalfOverlap`** (`44D` + PR #1), **polarity-enforced `ConjSh = 0` / `SemStCAS(G) = O(log u)`** (`44C`/`44F`), **polynomial `TV0` / `anchored` or joint bounds on `turns` and log-slope magnitude** (`43B`/`43C` + PR #3), or **hierarchical `P_slp = poly(n+u)`** (`44E`) across all reachable closed-UTLC S8S10 nets.
2. **Boss 2 — Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` & Full UTLC)**: Unconditional $\Omega(u^{3/2})$ lower bounds seal all 6 restricted point-evaluation tiers up through `Model_ReassocEval` (`40D–40F`), while PR #4 (`prototypes/alts1_finite_state/`) demonstrates a family-specific online $O(n+t)$ finite-state decision prototype on `AltB68B0101_S1(m)` bypassing point evaluation; generalizing non-pointwise / relational BK decisions to full UTLC remains open.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
