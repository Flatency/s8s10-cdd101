# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.1)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Latest Master Syntheses:** [Sprint 28 (14 Tracks)](./docs/sprint28_14track_synthesis_zh.md) · [Sprint 29–30 (20 Tracks)](./docs/sprint29_30_master_synthesis_zh.md)

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

---

### Headline Highlights (v4.1 — Sprints 28–30)

- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.3.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `17/17` tests)**:
  - **Lazy Free-Group Boundary-LCP + Conjugate-Power + Cylinder Suffix-Stripping + `O(1)` Cached `base_pt_idx` Pair-Query Fast-Path** preserving all 10 GPU/ASIC POD struct widths bit-for-bit (`L0Slot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`, `IOMsg=32B`) and `0` runtime heap allocations.
  - **Best of Both Worlds (ZERO regression)**: **`tests_eal` (`532/532`) in `1.73 ms` (4T, `0` L1 allocs)**, **`Comm4_Sq(3)` sub-second `982 ms` (`3.71×` faster than `ls10_v38`)**, **`DoubleConj_m(4 / 5 / 6)` crushed to `5.45 / 10.01 / 25.12 ms`** (`60.5×` faster vs `v0.2.0`, `1,521×` vs `v3.7`), `tests 1,197/1,197` (`1.085×` faster than `v0.2.0`), `uni.blc` Tower-2 `50/50` (`1.231×` faster than `v0.2.0`), `Comm4_Sq(4)` ($8.45\times 10^{182}$ b) `93.9k u/s`, `Omega(200k)` strict $O(1)$ (`peak_ropes=16, peak_bits=1, 0` leaks).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.2` (`engines/in4in_cuda_v02`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings)**:
  - Device-side stackless Layer-1 `Pure-F⁺`/`Transport`/`RepMod`/`BigLimb` kernel + Per-Warp 128B Bump-Arena (`178.97×` allocator speedup vs global FreeList, coalescing **`26.0% → 100.0%`**) + `-dlcm=cg` L2 coherence.
  - Real NVIDIA RTX 4080 silicon: batched `Omega(65,536×1,000)` **`1.596 GIPS` / `715.51 GB/s`** (`100%` coalescing), batched `tests_eal(65,536)` **`532/532` exact BLC parity** (`100%` coalescing & warp uniformity), and **`21 / 21` full-device zero-host-roundtrip non-EAL benchmarks** (including 72-bit GPU `BigLimb` `SqAltF0F1(5)`, full NF `Comm4_Sq(1..2)`, GPU `RepMod` `FC6/10`, `RC2^40`, `Omega(100k)`) with **`100%` bit-for-bit parity and `0` leaks across all 8 slabs**.
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`)**:
  - 3 GLSL 460 compute shaders using `OpMemoryModel Logical Vulkan` (`6/6` `.spv` binaries verified `exit=0` under `spirv-val --target-env vulkan1.3`); live headless RTX 4080 Vulkan 1.4.351 execution achieves **`1.8004 GIPS`** on batched `Omega(16k×1k)` (`1,268×` 1T CPU), `92.04 M-evals/s` stackless L1 oracle, `139.05 Mops/s` `CTL_ERA`, `0` leaks / `0` torn reads.
  - 5-module (`1,672`-line) synthesizable IEEE 1800-2017 SystemVerilog RTL core (`in4in_l0_pe`, `in4in_ctl_memo_cam`, `in4in_ctl_era_freelist`, `in4in_top`) + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks) + Alveo U280 FPGA & TSMC 5nm ASIC (`266.2 GIPS @ 55W`, `403×` RTX 4080 GIPS/W) area/power model.
- **Unified 88-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`)**:
  - **`88` modules / `181,369` lines / `5,820` public theorems (`6,717` total)**, `Init`/`Std`-only (`79` standalone + `9` live upstream bridges to `s8s10-bookkeeping`, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **28 New Machine-Checked Modules in v4.1 (Sprints 28–30)**:
    - **First Unconditional Non-EAL Conjecture A Closure (`FixedOrderSTLCNearLinearBK.lean`)**: proves deterministic $O((n+u)\log^c(n+u))$ Word-RAM time on stratified non-commuting duplication traces (`r_nc = 0, 1, O(1)`) with zero-vacuity parametric `∀k` `RC2^k`/`BIN_SEL_1`/`C2 C2` witnesses + `STLC_k + fix` feedback phase transition.
    - **Four Independent Bridges to Deterministic `PolyRAM` & Online Jeż Compression**: `CanonicalSemWidthPolyRAM.lean` (minimal canonical `W_sem(g) ≤ T.leafCount`, `W_sem ≤ poly(u) ⇒ PolyRAM`), `S8S10NoCommSelfResonance.lean` & `S8S10BetaDriftNoDeepFF.lean` (25-rule Kirchhoff laws + mirror-cancel terminal sinks `RStrict ≤ 2`), `GoIFanCrossingInvariants.lean` & `SameSlotNonEmptyCrossingLaw.lean` (bijective empty-push slot exclusion + disjoint same-slot cones removing global `cPf`), `CompactMaterializationCertSize.lean`, `OnlineNonMirrorRopeBalance.lean`, and `OnlineJezRecompressionPotential.lean` (`100%` `O(1)` UID-hit deterministic online Jeż `Bit-RLSLP` + 4-component dual RAM potential $\Psi$).
    - **Complete Model-Separation, Word-Width & Las Vegas Lower-Bound Hierarchy**: `ModelW2VsW1Separation.lean` & `BKWorkloadW2Separation.lean` (`W2-Pure ⊊_{Θ(log N)} W2-IO =_Θ W1` on genuine 1-bit `Pure-F⁺` BK workloads), `CompressedWordCellProbeBounds.lean` (address-free IT tree proving exact $w = \Theta(\log N)$ phase transition, $p$-pass cut $pB=\Omega(k/\log N)$, Las Vegas commutator `DISJ_k` probe bound $\Omega(k/\log N)$), `UTLCRoutingAbsorptionBarrier.lean` (degree-3 routing-tax, copy-tax & scope-depth slot-offset barriers), `BFLWReachabilityObstruction.lean` (4-layer `SLP → Closed UTLC` Layer-3 obstruction & PSPACE dichotomy), and `DynamicObservableBKQuotient.lean` (5-level strict quotient chain `L1 ⊊ L2 ⊊ L3 ⊊ L4 ⊊ L5` & irreversible schedule-independent History GC).
    - **Live Upstream `s8s10-bookkeeping` Closure (`6` new live bridges, `32,974` lines)**: `UpstreamB3FullClosure.lean` (`B3` **`10/10`**), `UpstreamPureFPlusOracleBridge.lean` (`7,154` lines, live Thompson-$F^+$ coordinates & active `BipolarAF` managers, `10/10` `Refinement` + `B2 (4,6,21)` + `B5-W2` + exact `pureFPlusOracle = refOracle` across `selfId`, `C2 C2 → C4`, `Omega`, `Separated`, `LampingCommCriterion`), `UpstreamO2O3NonVacuous.lean` & `UpstreamO2O3KeyedCommBeta.lean` (`6,935` lines, keyed `COMM`, live-`.dupPos` keyed $\beta$, 25-step whole-net `O3` `C2 C2 → C4`), `UpstreamO1O4Advance.lean` & `UpstreamO1O4GeneralDuplicating.lean` (`5,290` lines, parametric `∀n≥2` `churchId n` & `selfSpine k` `O4` + branching COMM trees & `church22Spine n` `O1`), plus GPU weak-memory PTX/HSA & ABA Treiber slab formalization (`WeakMemGPUSlabCTLIO.lean`).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `DoubleConj_m(5)` | `FC20_4step` ($1.21\times 10^{24}$ b) | `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.3.0`, `0 unsafe`)** | **`4.98` / `1.73 ms`** (`0` L1) | **`1,197/1,197`** (`1.085×` vs `v0.2`) | **`50 / 50`** (`10.96 s`, `1.231×` vs `v0.2`) | **`982 ms`** (4T, `3.71×` vs `v38`) | **`10.01 ms`** (`m=6`: `25.12 ms`) | **`6.66 ms`** (1T) | `200k`: **`16` Rope / `1` Bit** (`0` leaks) |
| **RTX 4080 CUDA `in4in_cuda_v02` (`SM 8.9`, real GPU)** | **`65k` nets `5.92 ms`** (`532/532`, `100%` coal) | — | — | `10k`: `1.90 s` (`m=1,2` full NF) | — | `FC10`: `209 ms` (GPU `RepMod`) | `65k×1k`: **`1.596 GIPS` / `715.5 GB/s`** |
| **RTX 4080 Vulkan 1.3 SPIR-V (`in4in_vulkan_spirv_rtl`)** | — | — | — | — | — | — | `16k×1k`: **`1.8004 GIPS`** (`0` leaks) |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.3.8`)** | `5.9 ms` / `2.3 ms` | **`1,197/1,197`** (`9.60 s`) | **`50 / 50`** (`9.93 s`) | `3.65 s` (1T) | **`5.05 ms`** (`3,012×` vs `v37`) | **`8.71 ms`** (1T) | `100k`: `16.97 ms` (`0` leaks) |
| **Converged `in4in_fused_rs` (`v0.3.0`, `0 unsafe`)** | `6.53` / `1.99 ms` | `1,196/1,197` | `50 / 50` | `2.33 s` (4T) | — | `11.96 ms` (4T) | `100k`: `11` L0 / `17` Memo |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `10 ms` (`67.8%` unary) | `1,196` (`68.8%` unary) | — | **TIMEOUT** | **TIMEOUT** | **TIMEOUT** | `12` (`0` unary) |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.3.0 (17/17 tests, 0 deps)
│   ├── in4in_cuda_v02/                        # Full-device zero-host-roundtrip RTX 4080 CUDA IN4IN-HW v0.2 (SM 8.9)
│   ├── in4in_vulkan_spirv_rtl/                # Portable Vulkan 1.3 SPIR-V shaders + IEEE 1800-2017 SystemVerilog RTL + cycle sim
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.8 (Rope-Cert + RepMod + Deque, 26/26 tests)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 88 unified zero-sorry Lean 4.24.0 modules (181,369 lines, 5,820 pub / 6,717 tot)
│       ├── verify_all_88.ps1                  # Windows one-command offline verifier (79 standalone + 9 upstream bridges)
│       ├── verify_all_88.sh                   # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Sprint 19–30 syntheses & hardware reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.3.0 (17/17 tests, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 88 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `79` modules are 100% standalone (`Init`/`Std`-only); `9` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (79 standalone; add -UpstreamS8S10Lib <path> for all 88/88)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_88.ps1
```
```bash
# Linux / macOS (79 standalone; set S8S10_UPSTREAM_LIB=<path> for all 88/88)
bash ./formalization/lean4/verify_all_88.sh
```

---

## Honest Remaining Open Frontier (`[开放]`)

1. **Unconditional Full `allAPP` UTLC `PolyRAM`**: Inductively proving directly from concrete S8S10 rewrite rules that closed UTLC keeps strict non-mirror `[F, F]` nesting depth `RStrict = O(1)` (or same-slot non-empty crossing `xfNonEmptyAtSlot = poly(u)`) across arbitrary closed $\lambda$-terms.
2. **Unconditional Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` online `eval_ops`)**: Eliminating `AltB68B0101_S1(m)`'s online `eval_ops = Θ(u^{3/2})` (exploiting Track 30C's constant `13`-state orbit finding) and closing the `O(log |D|)` vs `O(log M)` grammar-height gap in online Jeż recompression.
3. **Pure Closed-UTLC `Model W1/W2-IO` Super-Linear Lower Bound**: Determining whether any closed UTLC family can beat both degree-3 routing-tax and copy-tax absorption while achieving `Q · I_q / u → ∞` (or whether Layer-3 `beta`-drift obstruction universally blocks polynomial-`u` `BFLW` synthesis).
4. **Universal Full-UTLC Upstream Semantic Closure**: Lifting `UpstreamO1..O4` and `UpstreamPureFPlusOracleBridge` (`pureFPlusOracle = refOracle`) from parametric/keyed families to unrestricted dynamic `POL_MIX` stacks and arbitrary closed $\lambda$-terms.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
