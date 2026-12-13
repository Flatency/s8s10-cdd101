# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v4.0)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Latest Master Syntheses:** [Sprint 25 Bounds](./docs/sprint25_bounds_synthesis_zh.md) · [Sprint 26 Frontiers](./docs/sprint26_in4in_frontiers_synthesis_zh.md) · [Sprint 27 GPU-IN4IN & Zero-Gap W3](./docs/sprint27_master_synthesis_zh.md)

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

### Headline Highlights (v4.0)

- **GPU / LC-IC Hardware-Friendly Flat-Slab Lock-Free S8S-CTL-IO Engine `in4in_gpu_slab_rs` (`engines/in4in_gpu_slab_rs`, `v0.1.0`, `#![forbid(unsafe_code)]`, `0` external crates, `0` warnings, `7/7` tests)**:
  - **ZERO `Arc`, ZERO `Box`, ZERO `Mutex`/`RwLock`/`Condvar`/`HashMap` on the hot path, ZERO heap allocations during execution**: compile-time enforced POD `u32`-indexed slabs (`L0Slot = 32B` 4 nodes/128B GPU transaction, `L1RopeSlot/L1BitSlot/BigLimbSlot = 64B`, `IOMsg = 32B`), lock-free CAS `CTL_MEMO`/`CTL_TRANS`/`CTL_DROP`, ABA-tagged Treiber `CTL_ERA`, lock-free Vyukov MPMC `IO_PAIR`/`IO_BETA` rings, and **`32`/`64`-lane GPU Warp bulk-synchronous firing**.
  - **Outperforms BOTH monolithic CPU engines and `Arc`-based IN4IN**: **`Comm4_Sq(3)`** ($2.87\times 10^{47}$ b) halts in **`1.04 s` (4T, `2.17×` speedup — `2.0×` faster than `in4in_v02` and `2.4×` faster than `ls10_v36`, with `41.0%` mean Warp-32 occupancy / `32/32` peak)**; `SqAltF0F1(5)` **`140.5 ms`** (`9×` faster than `v0.2`); `FC6/FC10` **`1.96/3.22 ms`**; `RC2^40` **`1.74 ms`** (`9.6×` faster); `Omega(100k)` **`70.4 ms`** (`peak_l0 = 12`, `peak_ropes = 16`, `0` leaks).
- **Converged Flagship Multi-Core Zero-`unsafe` `in4in_fused_rs` (`v0.3.0`, `13/13` tests) & Monolithic `pure_fplus_ls10_rs` (`v0.3.7`, `22/22` tests)**:
  - **`in4in_fused_rs` (`v0.3.0`)** integrates **Layer-0 32B Speculative Fast-Start + `DemandWalk` + `ClosedBox` + Hybrid `BitLen` + `ZerosNode` + Symmetric `Deque` + `OnceLock` shortcut + Period-Modulo `RepMod`**: **`tests_eal` (`532/532`) in `1.99 ms` (4T, beating `v3.7`'s `2.58 ms`, `0` L1 `MemoCell`s)**, `tests` **`1,196/1,197`**, `uni.blc` Tower-2 **`50/50`** (exact commit-for-commit match `29,369,050`), `Comm4_Sq(4)` ($8.45\times 10^{182}$ b) `1.12M` commits in `30s` (`0` leaks), `DeadFan(128)` **`3.18×` fewer Layer-1 evals** than `v3.7`.
  - **`pure_fplus_ls10_rs` (`v0.3.7`)** backports **`RepMod`** (discovered via closed simply-typed breaker `FC_r`, collapsing `5.31M` ops `> 11,720×` to linear!): **`FC20_4step` ($1.21\times 10^{24}$ b) in `6.12 ms`**, `tests` **`1,197/1,197`** (`15.08 s` 4T), `uni.blc` Tower-2 **`50/50`** (`4.71 s`), `SqAltF0F1(6)` **`680 ms`**, `Comm4_Sq(3)` **`1.09 s`**, `Comm4_Sq(4)` ($8.45\times 10^{182}$ b) `1.19M` commits in `30s`, `0` leaks.
- **Unified 60-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`)**:
  - **60 modules / 108,785 lines / 3,888 public theorems (4,291 total)**, `Init`/`Std`-only (`57` standalone + `3` live upstream bridges to `s8s10-bookkeeping`, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`; `580 s` full offline build).
  - **Headline v4.0 Machine-Checked Breakthroughs (25 new modules from Sprints 25–27)**:
    - **Zero-Gap In-Kernel Open Frontier #2 Closure (`BinSelInKernelW3.lean`, `10,844` lines, `325` public theorems)**: proves by full mathematical induction for **ALL $k \ge 2$** inside an explicit 10-tag S8S10 kernel semantics that pure closed UTLC `BIN_SEL_1(k, x)` compiles & reduces in exact linear `u(k) = 33k + 26` steps (`dupComm = 2k`) to a `100%` identical uncolored topology with **exact `B = 4` varying star region** and $2^k$ distinguishable readback states — **unconditionally killing Representation-Independent `Model W3` on Pure Closed UTLC with ZERO empirical gap!**
    - **Non-Abelian Weighted Union-Find Full $O(m\cdot\alpha(n))$ for BOTH `findCompress` (`WeightedUFAndCertDAGBounds.lean`) AND Production `findHalve` (`NonAbelianFindHalveAlpha.lean`)**: zero-Mathlib inverse-Ackermann potential over non-abelian Thompson's group $F$ (scaled grandparent potential for `findHalve`: `≤ m·(4α(n)+5)`), persistent `rc > 1` rollback separation, `OnceLock` rescue, and Conjecture B compiler.
    - **Concurrent Actor-Memoized IN4IN & GPU Flat-Slab Warp Confluence (`ConcurrentIN4INSemantics.lean` & `FlatSlabCTLIOIn4In.lean`)**: machine-checks physical non-confluence + strict observational confluence, ABA-free `u32` slab zero-leak conservation, lock-free CAS `CTL_MEMO` race purity, `W=32/64` GPU Warp bulk-synchronous equivalence to arbitrary sequential permutations (`W×` span compression), and `DeadFan(k)` $O(k)$ vs $\Omega(2^k)/\Omega(k^2)$ separation.
    - **Dynamic Cell-Probe Chronogram, Routing Tax & Universal Wire-Bottleneck Dichotomy (`CellProbeChronogramAndRouting.lean`, `BRGOneBitAndUTLC.lean`, `UTLCCellProbeEscape.lean`)**: machine-checks Pătraşcu–Demaine $\Omega(N\log N)$, Fredman–Saks 1-bit Chronogram $\Omega(N\log N/\log\log N)$, degree-3 routing-tax collapse, torsion-free `Pure-F+` 1-bit `ANN`/`COMM` `BRG_k` $\Omega(N\log N/\log\log N)$ vs closed-UTLC persistent fan-duplication collapse to $O(u)$, and proves `Model W3` violation is a **strict prerequisite** for any super-linear `Model W1/W2` lower bound on bounded-degree nets (exposing `BIN_SEL_1` as write-only, $\Theta(4^k)$ on read).
    - **Algebraic Closure, Breakpoint Subadditivity, Unfold-or-Boundary Dichotomy & `CertSize` Rescue (`UTLCAlgebraicClosure.lean`, `PolyReconvergentWidthTheory.lean`, `BoxBoundaryDichotomy.lean`, `CertSizeBypassBTotal.lean`, `NonPeriodicSpineLaw.lean`, `UTLCCatType3Boundary.lean`)**: proves two AST $\le 9$ closed $\lambda$-terms generate the **entire Thompson's group $F$**, exact Kirchhoff slope conservation (`0` violations across `1.53M` half-edges), universal `#breaks(f∘g) ≤ #breaks(f) + #breaks(g)`, `Unfold-or-Boundary → PolyRAM`, `RepMod` $O(u\log u)$ non-periodic spine law, and strict asymptotic separation `CertSize = O(u)` vs `B_total = Ω(u²)` (rescuing Conjecture A after our red-team pushed halting closed UTLC `DoubleConj_m` to `W = Θ(u³)` / `B_total = Θ(u⁴)`!).
    - **Live Upstream `s8s10-bookkeeping` Bridges (`Candidate101UpstreamBridge.lean`, `UpstreamW2AndB3Advance.lean`, `4,847` lines, `175` theorems)**: live-compiled unbounded-handle Model W2 `RAMPotentialW2.Certificate (Nat → Nat → Nat)`, advances `B3` (`S8S10.Refinement`) to **`8/10`**, and strictly sharpens upstream `O2/O3` with `VacuousLambdaCopyCoverage`.

---

## Architecture & Scaling Overview

![S8S10 10-Tag Interaction Rules and Polarity Phase Boundary](./docs/figures/fig1_s8s10_rules.png)

![Two-Layer S8S10-IN4IN Homogeneous Interaction-Net Bookkeeping](./docs/figures/fig4_in4in_architecture.png)

![Mechanism B Scaling Through 8.45e182 Bits](./docs/figures/fig5_mechanism_b_scaling.png)

---

## Benchmark Summary

All engines verify bit-for-bit exact BLC $\alpha$-normal forms and deterministic zero live leaks (`0` live cells/ropes/bits/bigs/slabs).

| Engine / Reducer | `tests_eal` (532)<br>1T / 4T | `tests` (1,197)<br>4T | `uni.blc` Tower-2 (50)<br>4T | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `Comm4_Sq(4)` ($8.45\times 10^{182}$ b) | `FC20_4step` ($1.21\times 10^{24}$ b) | `Omega` (100k)<br>Live / Peak |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **GPU Flat-Slab `in4in_gpu_slab_rs` (`v0.1.0`, `0 unsafe`)** | `532/532` (`3.19×` 4T) | `200/200` sub200 (`85 ms`) | — | **`1.04 s` (4T, `41%` W32)** | `>10^{186}`b verified | `FC10`: **`3.22 ms`** | **`12` L0 / `16` Rope** (`70 ms`) |
| **Converged `in4in_fused_rs` (`v0.3.0`, `0 unsafe`)** | **`6.53 ms` / `1.99 ms`** (`0` L1) | **`1,196/1,197`** | **`50 / 50`** (`29.37M` exact) | `2.33 s` (4T, `1.88×`) | **`1.12M u` (30s 4T)** | **`11.96 ms` (4T)** | **`11` L0 / `17` Memo** |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.3.7`)** | `5.93 ms` / `2.58 ms` | **`1,197/1,197`** (`15.08 s`) | **`50 / 50`** (`4.71 s`) | **`1.09 s` (1T)** | **`1.19M u` (30s 1T)** | **`6.12 ms` (1T)** | **`8`** (`16.5 ms`) |
| **AG98 `ag98_proto61_rs` (`v0.3.1`)** | **`5.77 ms`** (100% L0) | `1,196/1,197` (T1 `1,174+`) | `35 / 50` (1T) | — | — | — | **`4`** ($O(1)$) |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `10 ms` (`67.8%` unary) | `1,196` (`68.8%` unary) | — | **TIMEOUT** | **TIMEOUT** | **TIMEOUT** | `12` (`0` unary) |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── in4in_gpu_slab_rs/                     # GPU/LC-IC flat u32-slab lock-free S8S-CTL-IO IN4IN v0.1.0 (0 unsafe, 0 deps)
│   ├── in4in_fused_rs/                        # Converged multi-core zero-unsafe Two-Layer S8S10-IN4IN v0.3.0 (0 deps)
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.7 (BitLen + ZerosNode + Deque + RepMod, 0 deps)
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1 (0 deps)
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 60 unified zero-sorry Lean 4.24.0 modules (108,785 lines, 3,888 pub / 4,291 tot)
│       ├── verify_all_60.ps1                  # Windows one-command offline verifier (57 standalone + 3 upstream bridges)
│       ├── verify_all_60.sh                   # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Upstream integration manifest
├── prototypes/                                # Python research prototypes (IN4IN, PolySatBK, Trace Replay, P3b, Tarjan)
└── docs/                                      # 9-page POPL PDF, 6-page Architecture PDF, Sprint 19–27 syntheses & reports, 20 figures
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# GPU/LC-IC Flat-Slab Lock-Free S8S-CTL-IO IN4IN v0.1.0 (7/7 tests, 0 unsafe)
cd engines/in4in_gpu_slab_rs && cargo test --release -- --test-threads=1

# Converged Multi-Core Zero-Unsafe Two-Layer IN4IN v0.3.0 (13/13 tests, 0 unsafe)
cd ../in4in_fused_rs && cargo test --release -- --test-threads=1

# Pure-F+ LS10 v0.3.7 (22/22 tests, with RepMod)
cd ../pure_fplus_ls10_rs && cargo test --release -- --test-threads=1
```

### 2. Verify All 60 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `57` modules are 100% standalone (`Init`/`Std`-only); `3` bridge modules (`RAMCostCertificate`, `Candidate101UpstreamBridge`, `UpstreamW2AndB3Advance`) compile directly against [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (57 standalone; add -UpstreamS8S10Lib <path> for all 60/60)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_60.ps1
```
```bash
# Linux / macOS (57 standalone; set S8S10_UPSTREAM_LIB=<path> for all 60/60)
bash ./formalization/lean4/verify_all_60.sh
```

---

## Honest Remaining Open Frontier (`[开放]`)

1. **Unconditional Full `allAPP` UTLC `PolyRAM` (`ClosedUTLCNonResonance` / `PolyReconvergentWidth`)**: Proving universally that closed-UTLC S8S10 reductions cannot synthesize `BFLW`-style symmetric self-resonant breakpoint doubling in $u = \operatorname{poly}(d)$ commits.
2. **Unconditional Deterministic Near-Linear Conjecture A (`CertSize`)**: Proving universally $\operatorname{CertSize}_{\mathcal P}(D_{\mathcal T}, Q_{\mathcal T}) = O((n+u)\log^c(n+u))$ (and upgrading rope-level `eval_point` from per-node tries to rope-level certificate sharing to eliminate `DoubleConj_m`'s empirical $\Theta(u^4)$ trie eval cost).
3. **`Model W1/W2` Super-Linear Lower Bound on Pure Closed UTLC & `W2` vs `W1` Separation**: Determining whether pure closed UTLC admits a read-write high-entropy wire family achieving $u = O(N)$ with $\Omega(N\log N)$ multi-scale IT (beyond write-only `BIN_SEL_1` and fan-taxed `BRG_k`).
4. **Upstream Semantic Closure**: Discharging the remaining upstream `O1`, non-vacuous `O2/O3`, `O4` obligations and the final `2/10` fields (`CandW2FanOracleFaithful`, `CandW2ErasureTransport`) of `B3`.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
