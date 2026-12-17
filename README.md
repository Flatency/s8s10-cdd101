# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.6)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A & Paper B Certified Blueprints:** [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md) · **Latest Master Syntheses (Sprints 31–38):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 37](./docs/sprint37_16track_dual_summit_synthesis.md) · **[Sprint 38 (8-Track Surgical Boss-Kill Synthesis)](./docs/sprint38_8track_boss_kill_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.6 — Sprint 38: 196/196 Zero-`sorry` Lean Modules, Honest 0/1 Boss-Kill Surgical Barriers, `ORLC38` All-Time Speedup Records & Deterministic Zero-KR `MatrixSLP`)

- **Unified 196-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`196` modules / `727,153` lines / `18,713` public theorems + `5,461` private = `24,174` total theorems**, `Init`/`Std`-only (**`167` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **8 New Machine-Checked Standalone Modules in v4.6 (Sprint 38: `+7,650` lines, `+279` pub / `+6` priv = `+285` total theorems; honest 0/1 Boss-kill verdict — neither Boss 1 nor Boss 2 unconditionally killed, so Minor `+0.1`)**:
    - **Boss 1 Surgical Barrier & Frontier Sharpening (`38A–38D`)**:
      - **`OrientedStCASProof.lean` (`38A`)**: Proves the **0-axiom impossibility theorem** (`theorem_no_local_per_wire_invariant_closes_stcas`: because `PA1 ∘ PA1` itself amplifies with `P=6`, no purely per-wire invariant can prove `StCAS_piece ≤ 1`), and replaces it with a **2-bit Kirchhoff node potential `φ ∈ {0, 1, 2}`** sealing all 6 amplifiers (`88/88` zero violations), leaving only `OpenObligation_UTLC_CommutatorBirthPotentialAlignment`.
      - **`LiftedNonIdCrossBoxProof.lean` (`38B`)** & **`Boss1SurgicalFalsifier.lean` (`38D`)**: Kernel-level `[证伪]` of `37A`'s `Open_LiftedS8S10_NonIdCrossBoxImpossibility` via 25-node, 7-step pure-`beta` closed term **`termMRef`** (`ab_in = (-1,-1) ≠ (0,0)`), sharpening to the surviving atomic lemma **`Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`** (`18/18` non-id `ab_in=(0,0)` betas trigger `caseB` lift; still implies 6th-degree `DetPolyRAM`); `38D` confirms `0 / 828` `PA1 ∘ PA2` / `StCAS_piece ≥ 2` breaches across `1,530` dualized-`B68` / Plotkin CBV-CBN CPS / $\eta$-expanded runs (proving duality and CPS preserve `fnDepth < argDepth`).
      - **`ExpCopyTaxQuasiPolyProof.lean` (`38C`)**: Proves exponential relaxation — even allowing $O(\log(n+u+2))$ self-sharing amplifications (`OpenFrontier_ClosedUTLC_LogBoundedSelfSharing`) still unconditionally implies **`FullUTLC_DetQuasiPolyRAM`** and closes narrow slit `L1` (`895/895` shared `ab=(0,0)` reconvergences across `43,003` `Cat` ops mirror-cancel with `0` amplification).
    - **Boss 2 All-Time Records, In-Support Non-Affine Barrier & Zero-KR `MatrixSLP` (`38E–38H`)**:
      - **`OneRunLoopCancelBreaker.lean` (`38E`)** & **`PiecewiseTreeSubDAGSharing.lean` (`38F`)**: `ORLC38` sets all-time speedup records (`0/30` mismatches): **`AltS1(4..12)` `3.45–4.25×` vs `OJ31`** (`138,302 → 40,105`), **`DoubleConj(1..5)` `5.13–8.26×`** (`0.69 ops/u`), **`AltS1 beta_ops` `17.5×`** (`OLS = 1.141`, $\Theta(u)$), and **controlled `sh=0` stabilizer loop `35.10×` collapse** (`26,534 → 756`, exact $\Theta(u)$). Crucially `[证伪]` local piecewise/cylinder-tree (`PieceTree38`, `OLS = 1.910`) collapse of `AltS1` by isolating the sole remaining $\Theta(m^3) = \Theta(u^{3/2})$ bucket `1run_to_giant_exp_slope`: in-support queries `(2, 001^k 0101)` ($k < t$) produce distinct exponentially exploding non-affine bit-lengths (`45 → 33,314,042`, `~26×`/step), proving any sub-$u^{3/2}$ breakthrough requires global DAG reassociation / algebraic cancellation.
      - **`OnlineMatrixSLPBKEngine.lean` (`38G`)**: Certifies deterministic **zero-Karp–Rabin `MatrixSLP` `equal`** across **`11,783` exact queries** (`0` mismatches, online height `1.31–3.11 log₂|D|`, `avgSt = 1.00–1.02` across all 14 benchmarks; ablating `CANON_LC` explodes to `1,333`).
      - **`GeometricHalfConjectureAProof.lean` (`38H`)**: Unconditionally proves `Q_dual = O(n+u)` and anchor-split decomposition, constructs `ChainedBilatPureF(m)` proving both `CG-1` and `CG-2` are essential, and reduces the geometric half of Conjecture A to the single open lemma **`UTLC-CG2`**.
  - **Upstream `s8s10-bookkeeping` Clean Revision & PR #27 (v4.5, `[机证]`)**:
    - Submitted [Flatency/interaction_nets_s8s10_bookkeeping_proposition#27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27) adding 3 upstream modules (`47,246` lines, `1,163` theorems: `AllLAPPGrandSlam.lean`, `MixedPlacementMaskRead.lean`, `PlacementTrichotomy.lean`), passing 100% of upstream CI gates (`lake --wfail build S8S10`, `verify.py audit`, `verify.py full`).
  - **Foundation from v4.2–v4.5 (Sprints 31–37, `188` modules preserved byte-for-byte)**: includes `StCAS_piece ≤ 1` (`2,635/2,635` runs, `37D`), 2-hole `MatrixSLP` breaking Gap U4 (`37J`), coset Schreier graph Følner amenability (`37M`), `PAPER_B_BLUEPRINT.md` (`37O`), unconditional `allLAPP` `O1–O4` + physical machine grand slam (`36K`), constructive `T5` refutation & `maskRead` repair (`36I`), Placement Trichotomy (`36L`), unconditional `R_cm = 0` (`36B`/`36M`), `Stab_F(1) ≅ F × F` (`36O`), zero-Mathlib `Nat` Razborov (1992) two-sided-error `R_{1/3}(DISJ_k) = Ω(k)`, and `GrandUnifiedBKMathTheory.lean` (`35X`).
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
│       ├── lean_pkg/                          # 196 unified zero-sorry Lean 4.24.0 modules (727,153 lines, 18,713 pub / 24,174 tot)
│       ├── verify_all_196.ps1                 # Windows one-command offline verifier (167 standalone + 29 upstream bridges)
│       ├── verify_all_196.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Paper A & B Blueprints, Sprint 19–38 syntheses & reports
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

### 2. Verify All 196 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `167` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (167 standalone; add -UpstreamS8S10Lib <path> for all 196/196)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_196.ps1
```
```bash
# Linux / macOS (167 standalone; set S8S10_UPSTREAM_LIB=<path> for all 196/196)
bash ./formalization/lean4/verify_all_196.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in Sprint 38)

With Sprint 38's 0-axiom per-wire impossibility (`38A`), `termMRef` refutation of `37A` (`38B`), $O(\log u)$ self-sharing `DetQuasiPolyRAM` relaxation (`38C`), `ORLC38`'s in-support exponential non-affine length barrier (`38E`), deterministic zero-KR `MatrixSLP` (`38G`), and `Q_dual = O(n+u)` (`38H`), the remaining open frontier is narrowed to **2 surgical atomic targets**:

1. **Boss 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)`**: Purely per-wire invariants are provably impossible (`38A`) and `termMRef` refutes the unguarded `37A` lemma (`38B`). The surviving exact atomic obligations are `38A`'s 2-bit Kirchhoff potential alignment (`OpenObligation_UTLC_CommutatorBirthPotentialAlignment`), `38B`'s **`Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`** (`18/18` verified), or `38C`'s exponentially weaker **`OpenFrontier_ClosedUTLC_LogBoundedSelfSharing`** (sufficient for `DetQuasiPolyRAM` & closing slit `L1`).
2. **Boss 2 — Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` & Full UTLC)**: `ORLC38` (`38E`) proves no local piecewise/cylinder-tree evaluator can break $\Theta(u^{3/2})$ on `AltS1` due to in-support exponential non-affine bit-lengths (`1run_to_giant_exp_slope`), so sub-$u^{3/2}$ requires global DAG reassociation / algebraic cancellation; on the geometric half, `38H` reduces Conjecture A to the single open lemma **`UTLC-CG2`**.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
