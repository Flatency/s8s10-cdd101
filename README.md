# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.3)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Latest Master Syntheses (Sprints 31–35):** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · **[Sprint 35 (24-Track Grand Math Monograph)](./docs/sprint35_24track_grand_math_synthesis.md)**

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

> **Epistemic Discipline**: `[机证]` = machine-checked zero-`sorry` Lean 4.24.0 proof; `[已证]` = Rust/CUDA executable test & ABI verification; `[实测]` = empirical CPU/GPU benchmark observation; `[证伪]` = explicit falsification of an earlier conjecture/naive route; `[开放]` = remaining open pure-mathematics frontier.

---

### Headline Highlights (v4.3 — Sprint 35: 24-Track Grand Unified BK Mathematical Theory + Universal `O4` Closure)

- **Unified 151-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`, `[机证]`)**:
  - **`151` modules / `555,778` lines (surpassing 0.55M lines!) / `13,590` public theorems (`17,874` total)**, `Init`/`Std`-only (**`126` standalone + `25` live upstream `s8s10-bookkeeping` bridges**, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
  - **24 New Machine-Checked Modules in v4.3 (Sprint 35: `21` standalone + `3` live upstream bridges, `+140,673` lines, `+3,875` pub / `+4,824` total theorems)**:
    - **Both `O1` AND `O4` Now Unconditionally Closed for ALL Normalizing Closed UTLC Terms (`UpstreamO4ArbitraryContextClosure.lean`, `35V`) + Universal Static `O2/O3` & Signed `zshift` 7-Pillar Closure (`35U`, `35W`)**:
      - Alongside `32H`'s global `∀t` `O1` Church–Rosser confluence, **`35V` (`25,618` lines / `434` theorems) unconditionally closes upstream `LampingFrozenCompleteness.ExpansionClosed`, `ReachableSourceReference.ExpansionClosed`, and universal completeness `∀ {t v}, t.Closed → t.NormalFormOf v → O4Cert t v`** (simultaneously bundling `O4 + O1 + Halts + DupPosFree + ReadsRoot v + CoversNeeded + FrozenHalt`)!
      - **`35U` (`19,722` lines / `473` theorems)** proves all-26-rule `StaticStackSafeNet` preservation without `decide`, closes **all closed affine and linear UTLC terms on the physical `FrontCopyMachine`**, and reduces universal `O2 + O3` to a single pure `Prop` obligation (`SharpRemainingStepObligation`).
      - **`35W` (`18,515` lines / `534` theorems)** introduces signed `zshift` group actions, proves unconditional `∀ t refInit` `DelimiterBalancedPolMix`, and closes all **7 pillars** (`O1+O2+O3+O4+B2(4,6,21)+B3(10/10)+B5-W2 NearLinearRAM c=1`) over $3^{|w|}$ arbitrary-word architectures.
    - **Adversarial Falsification of `R_zz=0`/`R_ca≤1` + Discovery of `StCAS ≤ 1` (`371/371` Across All 5 Schedules) & Exponential `O(log u)` `QuasiPolyRAM` Relaxation (`StaticRzzZeroAndRcaBound.lean`, `35G`)**:
      - Falsifies `R_zz=0` (`SelfChain_Y30_k`), syntactic `R_ca≤1` (`M1_Iter`), and linear-spine `R_ca_sem≤1` (`M1_Both_Y30`), while isolating the unbroken invariant **`StCAS ≤ 1 & R_cm_sem = 0`** (`371/371` across all 5 schedules, `7,059` `ab=(0,0)` nodes vs `BFLW_QBF` `StCAS = 3→4→5`).
      - Proves `W_sem(i) ≤ B · (|D|+1)^{StCAS+1}`: **`StCAS ≤ 1 ⇒ 4th-deg DetPolyRAM`**, and exponentially relaxes the `DetQuasiPolyRAM` threshold from $O(\log\log u)$ to **`StCAS = O(\log u)`**!
    - **`AltB68B0101_S1(m)` Geometric Oracle: Node-Local $\Theta(u^{3/2})$ Wall vs Cross-Node Global `N_global_jet = Θ(u)` & Relative Loop `N_rel_jet_loop = m + 9 = Θ(√u)` (`35L + 35H + 35J + 35K`)**:
      - `AltS1RelativeJetEntropyBound.lean` (`35L`) measures all four intrinsic covering numbers on `AltS1(2..12)` and `AltRec(2..5)`: every node-local cache (`N_point`, `N_jet`, `N_shift_slope`) is locked at $\Theta(u^{3/2})$, whereas **cross-node global 1-jets collapse to exact linear `N_global_jet = Θ(u)`** and **relative collision-loop 1-jets collapse to `N_rel_jet_loop = m + 9 = Θ(√u)`**!
      - `CausalCollisionSpanLCDA.lean` (`35H`, 7,081 real collisions) proves 100% asymptotic shift homology conservation (`89.45%` of `COMM` decided in $O(1)$) and 100% `ANN` Tree-LCDA; `JointRelativeAffinePairEval.lean` (`35J`) collapses shared/shifted 2D ladders (`62.09×` / `30.55×`) and pinpoints single-sided `BetaQuery` (`33.5%–44.2%`, $\Theta(u^{3/2})$) on `AltS1`; `GrammarCompressedPQNormalForm.lean` (`35K`) compresses $(x_0 x_2)^{2^{30}}$ to `4` `GeoPow` nodes and collapses `AltS1` normal-form size from $6.8^m$ to polynomial $\Theta(m^3)$ (`2.05×` faster eval vs `OJ31`).
    - **Quantitative Multi-Types Beyond STLC (`35R`) & 7-Level `STLC_k + fix` Phase Transition (`35S + 35Q + 35T`)**:
      - `IntersectionTypeCopyRankBK.lean` (`35R`, `157` theorems) strictly surpasses STLC (covering untyped self-applications $\delta_I, \delta_{C_2}$ and unbounded box nesting $\forall k \ge 2,\; C_k C_2$ at constant copy-rank $r(\Pi)\equiv 2$), proving unconditional near-linear BK $O(2^r(n+u)\log^c(n+u))$ for all constant-rank strongly normalizing untyped terms.
      - `StratifiedFixpointPhaseTransition.lean` (`35S`) classifies 7 levels of recursive feedback (levels 1–5 satisfy Conjecture A; level 6 including `Y30_nest` satisfies `DetPolyRAM`; `DetPolyRAM ↔` absence of $O(1)$-cost persistent level-7 amplification); `FourInvariantExactImplications.lean` (`35Q`) gives the complete 16-row truth table over 5 invariants proving `PolyBound(W_sem^FG) ⇔ PolyBound(‖J̄‖_lad)` is uniquely weakest sufficient; `ConfluentDualPotentialRAM.lean` (`35T`) proves the constructive 4-component Word-RAM potential $\Psi$.
    - **Five-Pillar Grand Unified BK Mathematical Monograph (`35A–35F, 35I, 35M–35P, 35X`)**:
      - Constructive polarized dagger groupoid/multicategory $\mathcal{B}_{\mathrm{S8S10}}$ (`PolarizedBKMulticategory.lean`, `35A`), breakpoint 1-cocycle $J_g \in Z^1(F,\mathrm{Div})$ with $J\notin B^1$ (`BreakpointCocycleAlgebra.lean`, `35B`, `298` theorems), ladder-quotient cocycle (`LadderQuotientCocycle.lean`, `35C`), Girard–Regnier $\Lambda^*$ 17-axiom faithful embedding (`DynamicAlgebraThompsonEmbed.lean`, `35D`), full-schedule static GoI execution formula invariance $\mathrm{Ex}(G')=\mathrm{Ex}(G)$ (`StaticGoIExecutionInvariance.lean`, `35E`, `8,043` lines), pure-AST Hyland–Ong visibility & 0-level well-bracketing (`HOVisibilityWellBracketingBK.lean`, `35F`), 2-adic ultrametric 1-jet sheaf (`DyadicUltrametricJetSheaf.lean`, `35I`, `260` theorems), 4-tier online separation `PerNodeMemo ⊊ JetMemo ⊊ ShiftJetMemo ⊆ PairedW1` + $R$-epoch Chronogram (`CrossNodeJetModelLowerBounds.lean`, `35M`), budget-reachability hierarchy $\mathcal{W}\supset\mathcal{D}\supset\mathcal{R}_u\supset\mathcal{O}_u$ (`UTLCReachabilityResourceAlgebra.lean`, `35N`), tropical semiring & Andrew Newton polygon duality (`TropicalPiecewiseAffineDuality.lean`, `35O`, `343` theorems), Cannon–Floyd–Parry + bidirectional Fordham + Cheeger expansion (`ThompsonFMetricGrowthGeometry.lean`, `35P`, `228` theorems) — all type-checked together in **`GrandUnifiedBKMathTheory.lean`** (`35X`, `6,188` lines / `241` theorems, single master theorem `theorem_candidate101_grand_unified_bk_math_master`).
  - **Foundation from v4.2 (Sprints 31–34, `127` modules preserved byte-for-byte)**: includes from-scratch zero-Mathlib `Nat` proof of Razborov (1992) two-sided-error `R_{1/3}(DISJ_k) = Ω(k)` (`TightSubLogAndTwoSidedDisjLB.lean`), online deterministic `MatrixSLP` closing `U4` (`OnlineMatrixSLPConcatPotential.lean`), 8-tier hardware model separation & `W2-Pure ⊥ PerNodeMemo` incomparability (`GlobalUTLCComplexityTightGap.lean`), and global `∀t` `O1` confluence (`UpstreamO1O4GlobalCommConfluence.lean`).
- **Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.5.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `27/27` tests PASS `[已证]`/`[实测]`)**:
  - Preserves all 10 GPU/ASIC POD struct widths bit-for-bit (`L0Slot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`, `IOMsg=32B`), `0` runtime heap growth, `0` leaks across all 28 preallocated slab/ring/table capacities.
  - Combines `v0.4.0` (`32B` `L0BkSlot` `base_pt_idx` + 1-cycle `head64`, flat-slab `CtlOrbitTable` + bidirectional `ZEntry`, mirror-aware folder + 2-way lock-free `CtlCancelTable`) with `v0.5.0`'s three upgrades: **`O(1)` leading-`0` affine skip** packed inside existing `64B` `L1RopeSlot`, preallocated flat-slab Myers skew-binary **`LeftSpineJump`** (`≤ 24` hops on 4th-power-free `Fibonacci_500`), and 4-bucket **`SchedPolicy::BetaFirst`**.
  - **Measured gains**: `tests_eal` (`532/532`, `0` L1 allocs), `tests` (`1,197/1,197`, **`651.56M` L1 steps**: `-4.19%` vs `v0.4.0`, `-17.3%` vs `v0.3.0`), `uni.blc` Tower-2 (`50/50`, **`333.07M` L1 steps**: `-5.02%` vs `v0.4.0`, `-48.1%` vs `v0.3.0`), `Comm4_Sq(3)` 4T **`2.26×`** faster same-session under `BetaFirst` (`peak_l0` `2.37×↓`), `SqAltF0F1(6)` 4T **`1.26×`** faster (`-10.1%` L1), `DoubleConj_m(8)` sub-10ms (`9.45 ms` quiet `v0.4.0`; `v0.5.0 BetaFirst` `-9.7%` L1 & `1.36×` faster same-session), `AltB68B0101_S1(8..16)` `-3.5%` to `-16.8%` L1 (`13,986` left-spine hops saved at `m=16`), `Omega(200k)` strict $O(1)$ (`peak_l0=12, peak_ropes=18, peak_bits=2, peak_ze=0`). See [docs/in4in_gpu_slab_v05_report.md](./docs/in4in_gpu_slab_v05_report.md).
- **Full-Device Zero-Host-Roundtrip RTX 4080 CUDA `IN4IN-HW v0.3` (`engines/in4in_cuda_v03`, `nvcc 12.8 -arch=sm_89`, `/W4` `0` warnings, `11/11` POD `static_assert` `[实测-GPU]`)**:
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
│       ├── lean_pkg/                          # 151 unified zero-sorry Lean 4.24.0 modules (555,778 lines, 13,590 pub / 17,874 tot)
│       ├── verify_all_151.ps1                 # Windows one-command offline verifier (126 standalone + 25 upstream bridges)
│       ├── verify_all_151.sh                  # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Original Track A upstream integration manifest
├── prototypes/                                # Python research prototypes
└── docs/                                      # POPL PDF, Architecture PDF, Sprint 19–35 syntheses & hardware reports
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

### 2. Verify All 151 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `126` modules are 100% standalone (`Init`/`Std`-only); `25` bridge modules compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (126 standalone; add -UpstreamS8S10Lib <path> for all 151/151)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_151.ps1
```
```bash
# Linux / macOS (126 standalone; set S8S10_UPSTREAM_LIB=<path> for all 151/151)
bash ./formalization/lean4/verify_all_151.sh
```

---

## Honest Remaining Open Frontier (`[开放]`, Sharpened in `GrandUnifiedBKMathTheory.lean`)

1. **Frontier A — Unconditional Full-UTLC `DetPolyRAM(n+u)` / `DetQuasiPolyRAM(n+u)`**: With `35G` isolating `StCAS ≤ 1 & R_cm_sem = 0` (`371/371` across all 5 schedules) and proving `W_sem(i) ≤ B · (|D|+1)^{StCAS+1}`, proving **`StCAS = O(1)`** from static GoI (`35E`) + polarized multicategory (`35A`) + breakpoint 1-cocycle (`35B`) immediately closes **4th-degree `DetPolyRAM`**, while even relaxing to **`StCAS = O(\log u)`** unconditionally closes **`DetQuasiPolyRAM`** (or equivalently proving the strictly weakest sufficient condition `PolyBound(W_sem^FG)` from `35Q` or dynamic WBV persistence from `35F`).
2. **Frontier B — Deterministic Near-Linear Conjecture A (`Gap U3` on `AltB68B0101_S1`)**: `35L` proves every node-local cache hits $\Theta(u^{3/2})$ on `AltS1`, while **cross-node global 1-jets drop to `N_global_jet = Θ(u)`** and **relative collision-loop 1-jets collapse to `N_rel_jet_loop = m + 9 = Θ(√u)`** — opening the concrete algorithmic path via cross-node canonical 1-jet sharing + relative-loop compression (or else proving a genuine closed-UTLC `PairedW1` / `W1` super-linear lower bound).
3. **Frontier C — Completing the Remaining Two Upstream `s8s10-bookkeeping` Obligations (`O2/O3` & `POL_MIX`)**: With **both `O1` (`32H`) AND `O4` (`35V`) now 100% unconditionally closed for all normalizing closed UTLC terms**, `35U` reduces universal `O2 + O3` to a single pure `Prop` (`SharpRemainingStepObligation`), and `35W` leaves only 2 remaining rules for full universal signed-depth `POL_MIX` bisimulation.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
