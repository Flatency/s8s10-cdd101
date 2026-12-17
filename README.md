# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.4)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A Certified Spec Blueprint:** [docs/PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · **Latest Master Syntheses (Sprints 31–36):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · **[Sprint 36 (24-Track Endgame Synthesis)](./docs/sprint36_24track_dungeon_endgame_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.4 — Sprint 36: Unconditional `allLAPP` `O1–O4` Grand Slam, Constructive `T5` Refutation & `maskRead` Repair, Unconditional `R_cm=0`, `AltS1` Anatomy, and `in4in_gpu_slab_rs v0.6.0`)

- **Unified 174-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`174` modules / `690,731` lines / `17,229` public theorems + `5,423` private = `22,652` total theorems**, `Init`/`Std`-only (**`145` standalone + `29` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **23 New Machine-Checked Modules in v4.4 (Sprint 36: `19` standalone + `4` live upstream bridges, `+134,953` lines, `+3,639` pub / `+4,778` total theorems)**:
    - **Unconditional `allLAPP` Grand Slam (`O1–O4` + Physical Machine) Across ALL Closed UTLC (Normalizing AND Diverging!) (`UpstreamO1O4GrandSlamContract.lean`, `36K`)**:
      - Proves exact physical `LAM × APP` conservation (`allLAPP_betaCount_eq_loSteps`) and unconditional halting equivalence `Halts compareRequests (refInit allLAPP t) ↔ ∃ v, t.NormalFormOf v` for **every closed UTLC term** (both normalizing and diverging, zero normalization hypothesis!).
      - Simultaneously closes all four upstream public obligations **`O1 + O2 + O3 + O4`** across all four upstream observers and bridges directly to the live zero-overhead physical machine `FrontCopyMachine.implementation` (`CostBound (fun _ u => u)`, `allLAPP_physical_machine_grand_slam`).
    - **Constructive `T5` Refutation & `maskRead` Repair of Upstream Mixed-Placement `Contract`/`O3` (`UpstreamO2O3SharpObligationAttack.lean`, `36I`) + Placement Trichotomy (`UpstreamAllAppPlacementBridge.lean`, `36L`) + `POL_MIX` 11/12 Closure (`UpstreamPolMixFullStepClosure.lean`, `36J`)**:
      - **`36I`** constructs concrete closed UTLC term **`T5`** (24-step oracle-free native reduction with `hasRootLambdaCopy = true`), machine-checks `T5_no_scoped_reading`, and proves **`upstream_contract_unsatisfiable`** & **`upstream_O3_refuted`** for mixed placements under scalar `withScopes`, while establishing the strict 4-level readback hierarchy `ReadsRoot ⊊ stackRead ⊊ withScopes ⊊ maskRead` (with per-key `maskRead` reading both `T3` and `T5`) and 26/26 rule preservation on `BoxScopedBalancedNet`.
      - **`36L`** proves global `O1` confluence for every placement $A$ and the exact **Placement Trichotomy** on $K\,(D^n\,I)\,\Omega \to I$: `allAPP` diverges under all schedules, `allLAPP` halts in exponential $12\cdot 2^n - 6n + 5$ steps, whereas **`mixedArgGate` halts in linear $4n + 15$ steps** (`0` COMM, `0` `LAPP×DUP-`, `0` rot).
      - **`36J`** unconditionally closes 11/12 S8S10 rule families (including Rule 8 via `frozen_never_active`), exhibits 5 live kernel counterexamples sharpening `CompPolMixMachine`'s boundary, and delivers 3 live 7-pillar halting closures including `SelfC2 → numeral 4`.
    - **Unconditional `R_cm = 0` Across All of Thompson's Group $F$ (`36B`, `36M`) + `495/495` `StCAS_piece ≤ 1` Red-Team (`36A`) + Three Structural Roads to `StCAS = O(1)` (`36C`, `36D`, `36N`)**:
      - **`UnconditionalRcmZeroAndStrahler.lean` (`36B`)** and **`TropicalSubadditiveStrahlerAlgebra.lean` (`36M`)** unconditionally prove $P(g\circ h) + 1 \le P(g) + P(h)$ (`R_cm_piece = 0`) for ALL $g, h \in F$, permanently retiring any conjecture on $R_{\mathrm{cm}}$: **`StCAS_piece ≤ 1` alone ⇒ 4th-degree `DetPolyRAM`** and **`StCAS_piece = O(\log u)` alone ⇒ `DetQuasiPolyRAM`**.
      - **`StCASRedTeamAndDichotomy.lean` (`36A`)** falsifies local Z-trie sampling `StCAS_ztrie ≤ 1` while verifying exact global **`StCAS_piece ≤ 1` holds on `495 / 495` (100%)** closed-UTLC 5-schedule adversarial runs (vs `BFLW` `6→8→9`).
      - **`36N`** unconditionally proves `StCAS(M) ≤ r_min(M)` for all strongly normalizing untyped $\lambda$-terms; **`36D`** proves acyclic/1D traced spines imply `StCAS ≤ 1` and min-max $\min L = \max \mathrm{StCAS}$; **`36C`** proves conjugation = `demote` and reduces 6th-degree `DetPolyRAM` to the single Danos–Regnier path legality proposition `Open_S8S10_PathLegality`.
    - **`AltS1` Local-`id` Cascade Anatomy & Dyadic-Prefix Key (`36E`), `BetaQuery` Dualization to $\Theta(u)$ (`36G`), `Stab_F(1) ≅ F × F` (`36O`), and Complete Taxonomy (`36F, 36H, 36P, 36R, 36S, 36T, 36U, 36V, 36W, 36X`)**:
      - **`LoopJetMacroRecurrence.lean` (`36G`)** dualizes `BetaQuery` via $(U\cdot V)(o) \le o \iff U(o) \le V^{-1}(o)$, collapsing `AltS1` `BetaQuery` from $\Theta(u^{3/2})$ to exact linear **$\Theta(u)$** (`5.61×` faster `BetaQuery`; `1.77×` vs `OJ31` overall), isolating 100% of the residual $\Theta(u^{3/2})$ into `PairQuery`.
      - **`AltS1FiberBundleAnatomy.lean` (`36E`)** identifies the exact root cause of `AltS1` `PairQuery`: a $\Theta(m)$-deep **sub-slot local-`id` stabilizer wrapper cascade** $g_t = U_t \cdots U_1 \cdot H$ supported on $[0, 2.25 - 2^{-t}) \subset [0, 4)$ (invisible to integer `BBox`), proves recursive active-core normalization cuts `77.4%` of redundant collisions and collapses `Q_active_core` to exact **$\Theta(m^2) = \Theta(u)$**, and yields the exact `v0.7.0` online key (exact **dyadic-prefix support bounds `[lo_dy, hi_dy)`** + prefix-guarded local-`id` forwarding aliases).
      - **`StabilizerProductAndAnnCosetGeometry.lean` (`36O`, `6,526` lines / `389` theorems)** proves $\mathrm{Stab}_F(1) \cong F \times F$, $\mathrm{Stab}_F^0(1) \cong F \times \ker_F(\mathrm{sh}_\infty)$, $\mathrm{Stab}_F(1)\backslash F \simeq \mathrm{Dyad}_{>0}$, and trivial normal core; **`36F`/`36R`** falsify global-equivalence keys on `AltS1` (fiber size `1.01–1.03`) while collapsing 2D fiber-bundle SLPs by `8.40×–27.28×`; **`36H`** establishes the strict 6-tier online model chain; **`36U`** confirms `N_global_jet = O(u)` across `17` UTLC families (`57/57` runs); **`36P`** proves the 5-layer optimal cost decomposition; **`36S`** verifies all 10 GPU/ASIC POD layouts & zero-leak RC; **`36V`** constructs deterministic `Det23Dict` base-space Conjecture A; **`36W`** certifies the 6-stage [PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md); **`36X`** (`Sprint36DungeonEndgameMaster.lean`) unifies the entire Sprint 36 endgame.
  - **Foundation from v4.2–v4.3 (Sprints 31–35, `151` modules preserved byte-for-byte)**: includes universal `O1` (`32H`) & `O4` (`35V`) closures, zero-Mathlib `Nat` Razborov (1992) two-sided-error `R_{1/3}(DISJ_k) = Ω(k)` (`TightSubLogAndTwoSidedDisjLB.lean`), online deterministic `MatrixSLP` closing `U4`, and the 5-pillar `GrandUnifiedBKMathTheory.lean` (`35X`).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.6.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `32/32` tests PASS `[已证]`/`[实测]`)**:
  - Preserves all 10 GPU/ASIC POD struct widths bit-for-bit (`L0Slot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`, `IOMsg=32B`), `0` runtime heap growth, `0` leaks across all 29 preallocated slab/ring/table capacities.
  - Integrates three Sprint 35 mathematical upgrades at `0` extra struct bytes: **`35H` `O(1)` asymptotic-shift homology `sh_∞` `COMM` short-circuit** (bit 31 of `L1RopeSlot.kind_depth`, guarded by `a_orig != b_orig` & `!sh_is_clamped`), **`35I` exact `DyadInt`/`BBox` early-exit `Beta` & `COMM` bounds** (100% sound for all of Thompson's $F$), and **`35L` tail-iterative inert-wrapper stripping + flat-slab 2-way seqlock `CtlCoreJetTable`**.
  - **Measured gains (`v0.6.0` vs `v0.5.0` back-to-back)**: `tests_eal` (`532/532`, `0` L1 allocs), **`tests` (`1,197/1,197`, `390.37M` L1 steps: `-40.1%` vs `v0.5.0`, `-50.5%` vs `v0.3.0`, up to `3.82×` wall speedup at `9.34 s` unthrottled)**, `uni.blc` Tower-2 (`50/50`, `-7.9%` wall), `Comm4_Sq(1..3)` (`-51.5% / -34.3% / -13.7%` L1), `SqAltF0F1(6)` 4T (`-10.3%` L1), `DeadFan(4..128)` (`-33.9%` to `-11.1%` L1), `AltB68B0101_S1(4..16)` (`-31.0%` to `-8.0%` L1, `0` false LCP triggers), `Omega(200k)` strict $O(1)$ (`-3.9%` L1, `0` leaks). See [docs/in4in_gpu_slab_v06_report.md](./docs/in4in_gpu_slab_v06_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.3` (`engines/in4in_cuda_v03`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` POD `static_assert` `[实测-GPU]`)**:
  - Real NVIDIA RTX 4080 silicon: batched `Omega(65,536×1,000)` **`1.758 GIPS` / `788.1 GB/s`** (`+10.1%` vs `v0.2`, `100%` coalescing), `tests_eal(65,536)` `532/532` exact BLC parity, `C2 C2 → C4` **`0.95 ms` (`84.2×` speedup, `IO=0`)**, **`DoubleConj_m(4..8)` 100% on-GPU zero-host-roundtrip (`m=8` `461.2 ms`, exact `C8` NF, `lcpC ~ m^{2.15}`)**, **`34/34` non-EAL full-device benchmarks 100% bit-for-bit parity & `0` leaks** (`Omega(100k)` `IO=0`, `ze=0`, `peak_ropes` `83.8×↓`). See [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md).
- **Portable Vulkan 1.3 / SPIR-V Compute + Synthesizable SystemVerilog RTL (`engines/in4in_vulkan_spirv_rtl`, `[实测]`/`[已证]`)**:
  - `6/6` `.spv` binaries verified under `spirv-val --target-env vulkan1.3`, live RTX 4080 Vulkan **`1.8004 GIPS`** on batched `Omega(16k×1k)`, plus 5-module (`1,672`-line) IEEE 1800-2017 SystemVerilog RTL + zero-`unsafe` cycle-accurate Rust RTL simulator (`35,277` SVA checks passed, `0` leaks).

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Backend | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `DoubleConj_m(8)` (`C8` NF) | `AltB68B0101_S1(14)` | `Omega`<br>Live / Throughput |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Flagship `in4in_gpu_slab_rs` (`v0.6.0`, `0 unsafe`)** | **`0` L1 allocs** (`532/532`) | **`1,197/1,197`** (`390.4M` L1, **`-40.1%`** vs `v0.5`, **`3.82×`** unthrottled) | **`50 / 50`** (`-7.9%` wall vs `v0.5`) | **`-13.7%` L1 1T / `-10.4%` L1 4T BF** vs `v0.5` | **`shK=405`, `dBe=245`** (`0` leaks) | **`-8.9%` L1 / `-12.5%` wall** vs `v0.5` (`0` false trig) | `200k`: **`-3.9%` L1, `dBe=33,332`** (`0` leaks) |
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
│   ├── in4in_gpu_slab_rs/                     # Flagship zero-unsafe GPU-style flat-slab IN4IN v0.6.0 (32/32 tests, 0 deps)
│   ├── in4in_cuda_v03/                        # Full-device zero-host-roundtrip RTX 4080 CUDA IN4IN-HW v0.3 (SM 8.9, 1.758 GIPS)
│   ├── in4in_cuda_v02/                        # Earlier RTX 4080 CUDA IN4IN-HW v0.2 baseline (1.596 GIPS)
│   ├── in4in_vulkan_spirv_rtl/                # Portable Vulkan 1.3 SPIR-V shaders + IEEE 1800-2017 SystemVerilog RTL + cycle sim
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.8 (Rope-Cert + RepMod + Deque, 26/26 tests)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 174 unified zero-sorry Lean 4.24.0 modules (690,731 lines, 17,229 pub / 22,652 tot)
│       ├── verify_all_174.ps1                 # Windows one-command offline verifier (145 standalone + 29 upstream bridges)
│       ├── verify_all_174.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Paper A Blueprint, Sprint 19–36 syntheses & reports
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Flagship GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.6.0 (32/32 tests, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release --test verification -- --test-threads=1

# Pure-F+ LS10 v0.3.8 (26/26 tests, with Rope-Cert & RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1

# Bit-Exact Cycle-Accurate RTL Simulator (0 unsafe, 35,277 SVA checks)
cd ../in4in_vulkan_spirv_rtl/cycle_sim && cargo run --release
```

### 2. Verify All 174 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `145` modules are 100% standalone (`Init`/`Std`-only); `29` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (145 standalone; add -UpstreamS8S10Lib <path> for all 174/174)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_174.ps1
```
```bash
# Linux / macOS (145 standalone; set S8S10_UPSTREAM_LIB=<path> for all 174/174)
bash ./formalization/lean4/verify_all_174.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in `Sprint36DungeonEndgameMaster.lean`)

With **`36K`** unconditionally closing **`allLAPP` `O1 + O2 + O3 + O4` + physical machine** across **all closed UTLC terms (normalizing AND diverging)**, **`36I`/`36L`** completely characterizing the mixed-placement semantic boundary (`T5` refutation + `maskRead` repair + Placement Trichotomy), and **`36B`/`36M`** unconditionally proving **`R_cm = 0`** across all of Thompson's group $F$, the entire open frontier has been reduced to **2 sharp summit gems**:

1. **Summit Gem 1 — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)`**: With `R_cm_piece = 0` now an unconditional theorem (`36B`/`36M`) and `StCAS_piece ≤ 1` holding on `495/495` adversarial closed-UTLC 5-schedule runs (`36A`), the **sole remaining obligation** is proving **`StCAS_piece = O(1)`** (⇒ 4th-degree `DetPolyRAM`) or **`StCAS_piece = O(\log u)`** (⇒ `DetQuasiPolyRAM`) for closed UTLC (equivalently via `36C`'s Danos–Regnier `Open_S8S10_PathLegality`).
2. **Summit Gem 2 — Deterministic Near-Linear Conjecture A (`AltB68B0101_S1` & Full UTLC)**: With `36G` dualizing `BetaQuery` to exact $\Theta(u)$ and `36E` pinpointing `PairQuery`'s $\Theta(u^{3/2})$ root cause as a sub-slot local-`id` stabilizer wrapper cascade (`Q_active_core = Θ(u)`), the remaining open task is implementing exact **dyadic-prefix support bounds `[lo_dy, hi_dy)`** + prefix-guarded local-`id` forwarding aliases in `v0.7.0` to flatten `AltS1` to $\widetilde{O}(u)$, and proving the full-UTLC base-space covering bound (`36V`).

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
