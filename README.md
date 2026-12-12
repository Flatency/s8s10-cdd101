# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v2.0)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **Shareable 6-Page Architecture PDF (ZH):** [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf) · **Latest Synthesis Reports:** [Sprint 20–21](./docs/sprint20_21_synthesis_zh.md) · [Sprint 21B–22](./docs/sprint21b_22_synthesis_zh.md)

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

### Headline Highlights (v2.0)

- **Native Rust `Pure-F+` Engine `ls10_bk_rs_v35` (`engines/pure_fplus_ls10_rs`, `v0.3.5`, `0` external crates, `0` warnings, `17/17` tests, `0` leaks)**:
  - **Mechanism B Shattered Below $u^{1.3}$ Through $2.87 \times 10^{47}$ Bits** via Two-Ended Persistent Buffered Catenable Deque + Exact `U256/I256` + Native Zero-Slicing Coinductive **`Transport(L, X, Y, R)`** Prover (`trans_fb == 0`, `0/200` forged 128-bit KR false positives):
    - **`SqAltF0F1(4)`** ($u=4{,}889$, $3.10\times 10^{11}$ bits): **`23.01 ms`** (`822.7×` faster than `v3` `Halving`), `T_BK/(u log₂² u) = 0.895`.
    - **`SqAltF0F1(5)`** ($u=17{,}959$, **$2.76\times 10^{21}$ bits**): **halts natively in `125.07 ms`**, `T_BK/(u log₂² u)` **strictly decreasing across all 5 depths (`1.171 → 1.094 → 0.969 → 0.895 → 0.869`)**, OLS $\alpha = \mathbf{1.2139}$ (down from `2.67`).
    - **`Comm4_Sq(2)`** ($u=6{,}735$, $1.31\times 10^{13}$ bits): **`34.36 ms`** (`529.9×` faster than `v3`), `T_BK/(u log₂² u) = 0.806`.
    - **`Comm4_Sq(3)`** ($u=98{,}337$, **$2.87\times 10^{47}$ bits**, exceeds `u128::MAX`): **halts natively in `3.83 s`**, `T_BK/(u log₂² u) = 1.129`, OLS $\alpha = \mathbf{1.2751}$ (down from `2.98`).
  - **Real-World Regressions & Full Speedup**: **`1,197 / 1,197` (100% $\alpha$-eq!)** on `tests` (4T), **`13.60 s`** on `tests` (1T 5s, `-12.8%` vs `v3`), **`532 / 532`** on `tests_eal` (`6.36 ms`), **`50 / 50 (100%)`** on `uni.blc` Tower-2 (`7.18 s` 4T), `MultiQuery(24)` `2.55 ms`, `dist_12` `1.54 ms`, `RC2^40` `3.82 ms`, `evo_1034_200k` `516.4 ms`, `Omega_100k` `13.35 ms` (`8` live cells, $O(1)$).
- **AG98 Mainline Engine (`engines/ag98_proto61_rs`, `v0.3.1`, `0` external crates)**:
  - **`1,196 / 1,197`** on `tests` (`11.03 s` 1T), **`532 / 532` in `5.77 ms` (100% Layer-0)** on `tests_eal`, **beats Tromp `nf.c` on `uni.blc` Tower-1 (`1,174–1,177 / 1,197`)**, `RC2^40_NOT_C2g` in `0.316 ms`, `Omega_100k` in **`4` live cells**.
- **Two-Layer "IN for IN" Homogeneous Interaction-Net Bookkeeping (`prototypes/in4in_unified_fused/` & `prototypes/in4in_pure_lafont/`)**:
  - Computes BK itself as a **strictly first-order, strongly normalizing, schedule-independent Layer-1 interaction net** (zero third-layer Meta-Meta-BK!) with non-blocking Layer-0 `WaitPair` concurrency (up to `13,120` concurrent in-flight L0 steps / `132` active redexes).
  - **Exact Hardware Primitive Separation**: proves `Model W3 ⊊ Pure Memo-Free Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2)` — pure Lafont + Thompson Forward Shift already collapses `Omega(50k)` to $O(1)$ space, while IO-combinator actor `MemoCell` + `ERA` RC reclamation eliminates the $\Theta(2^d)$ distinct-input sharing wall across all 10 families (`106/106` lockstep, `95/95` readback, `60/60` 10-schedule confluence, `108/108` `leak_free = True`, **`Omega_50k` collapsed `2,084×` to `20` live `MemoCell`s (`O(1)`)**).
- **Unified 28-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`)**:
  - **28 modules / 31,602 lines / 1,321 public theorems (1,429 total)**, `Init`/`Std`-only (`27` standalone + `1` upstream bridge `RAMCostCertificate.lean`, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`; `139 s` clean offline build).
  - Newly added in v2.0 (7 modules): `RAMPotentialAndEffectiveBranch` (4-component $\Psi$, causal charging, unbounded-`cBr` strict separation), `CommComplexityAndDynObsEquiv` (`DISJ_1` impossibility, algebraic `INDEX_k`, commutator `DISJ_k`, closed-$\lambda$ gauge-invariance barrier, 4-level $\sim_{G,e}$ hierarchy), `Wave3CommBounds`, **`TransportCertKernel`** (`160` public theorems, 71 executable `CertDAG` rules, `checkCost ≤ 8·dag.length`, `Omega` staircase collapse, 0-axiom $2^{60}$ witnesses, $O(k)$ mid-inserted squaring family), **`CertifiedTraceWitnesses`** (pure-kernel live verification of real `SqAlt`/`Comm4`/`RC2^8`/`dist_4` execution traces), **`BidirectionalApartAndDeque`** (`156` theorems: bidirectional `Apart` + `rev` counterexample + `BufDeque` $O(1)$ head-drop & `Transport` equivalence), and **`SnapshotCutWidthBounds`** (representation-independent `Model W3` pigeonhole + order-preserving single-wire permutation obstruction).
- **Large-Scale Theory, Saturation & Information-Theoretic Audits**:
  - **Three-Pillar Slow-Poly Saturation (`prototypes/polysat_bk/`)**: 100% deterministic, zero-randomness, zero-unfolding, zero-Jeż coverage of **`30,564 / 30,564` (`100.00%`)** collisions across 75 UTLC benchmarks with sub-quadratic closure $|Cl|\sim N^{1.00..1.81}$ vs exponential `BFLW_QBF` blowup.
  - **2,029-Program BLC Information vs. BK Complexity Study ([docs/blc_info_vs_bk_report.md](./docs/blc_info_vs_bk_report.md))**: discovers Simpson's paradox reversal ($\rho_{\text{partial}}(L_{\mathrm{BLC}}) = -0.354$, amplification $\rho_{\text{partial}}(\gamma) = +0.559$), proves high-entropy random closed BLC terms (even with zero $K$-erasers) are `76%–83%` Layer-0 EAL-like, and falsifies STLC type-order monotonicity inside STLC (`nonlin_nesting_depth` dominates).
  - **$\Lambda_{\le 2}$ Binary Switch & `allAPP` vs `allLAPP` Phase Split ([docs/lambda2_litmus_and_lineage_report.md](./docs/lambda2_litmus_and_lineage_report.md))**: proves `FrontCopyFanHistory` achieves `0 / 30,000+` errors under pure lazy `allLAPP` (`dup_app == 0, rev_cancel == 0`) yet fails immediately under full optimal sharing `allAPP` (`RC2^3` `u=48`, `Apart`-on-`ANN` in `L_C2^4`) due to `dupPos >< app` polarity inversion + bidirectional `rev` cancellation.

---

## Architecture Overview

![Dyadic BK Geometry and Lazy GCSafeRope](./docs/figures/fig1_dyadic_bk_geometry.png)

![Dual Exact Models, Tropical BBox, and 5-Stage Compression Pipeline](./docs/figures/fig4_math_and_compression_principles.png)

![Byte-Exact Memory Layout in Native Rust](./docs/figures/fig6_rust_v3_memory_layout_bytes.png)

---

## Benchmark Summary

All tests are verified bit-for-bit against exact BLC $\alpha$-normal forms. Every Rust run deterministically verifies `live_ropes == 0 && live_bits == 0`.

| Engine / Reducer | `tests` (1,197)<br>1T (5s) / 4T (30s) | `tests_eal` (532)<br>Pass (Wall) | `uni.blc` Tower-2 (50)<br>Pass (4T) | `SqAltF0F1(5)` ($2.76\times 10^{21}$ b) | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `Omega` (100k)<br>Live Cells |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.3.5`)** | **`1,196` (`13.60 s`) / `1,197` (`19.98 s`)** | **`532` (`6.36 ms`)** | **`50 / 50` (`7.18 s`)** | **`125.1 ms`** ($\alpha=1.21$, `fb=0`) | **`3.83 s`** ($\alpha=1.28$, `fb=0`) | **`8`** ($O(1)$) |
| **AG98 `ag98_proto61_rs` (`v0.3.1`)** | **`1,196` (`11.03 s`)** (Tower-1 **`1,174+`**) | **`532` (`5.77 ms`, 100% L0)** | `35 / 50` (1T) | — | — | **`4`** ($O(1)$) |
| **Fused `IN4IN` (`prototypes/in4in_unified_fused/`)** | `106/106` lockstep, `60/60` 10-sched | `40/40` (`15.3 L1/u`) | — | `SqAlt(4)`: `340 L1/u` | `Comm4(2)`: `316 L1/u` | **`12` L0 / `8` L1 / `20` Memo** |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `1,196` (`17.50 s`, `68.8%` unary) | `532` (`10 ms`, `67.8%` unary) | — | **TIMEOUT (`dist_5` $\Theta(9^k)$)** | **TIMEOUT** | `12` (`0` unary) |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.5 (Deque + U256 + Transport, 0 deps)
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1 (0 deps)
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 28 unified zero-sorry Lean 4.24.0 modules (1,300+ public theorems)
│       ├── verify_all_28.ps1                  # Windows one-command offline verifier
│       ├── verify_all_28.sh                   # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Upstream integration manifest
├── prototypes/
│   ├── in4in_unified_fused/                   # Two-Layer Fused S8S10-IN4IN (Actor-Memo + Thompson Collapse + TransportLCP)
│   ├── in4in_pure_lafont/                     # 100% Pure Memo-Free Binary Lafont IN4IN separation explorer
│   ├── polysat_bk/                            # 100% Deterministic Three-Pillar Slow-Poly Saturation Engine
│   ├── bk_trace_replay/                       # Schedule-locked 6-backend BK Trace Replay Platform
│   ├── p3b_orbit_jump/                        # Pure-F trajectory + Pow orbit-jump
│   ├── symbolic_interval_tarjan/              # Symbolic affine intervals + contractPol + Tarjan rc==1
│   └── math_probes/                           # Causal copy-tax, Wave 2 P3b/DS/Tarjan, dist_k verifiers
└── docs/
    ├── S8S10_BK_Deep_Architecture_Guide.pdf   # 6-page publication-style architecture PDF (ZH)
    ├── sprint21b_22_synthesis_zh.md           # Sprint 21B + 22 9-track master synthesis
    ├── sprint20_21_synthesis_zh.md            # Sprint 20 + 21 10-track master synthesis
    ├── rust_ls10_v35_report.md                # Native Rust v3.5 Deque + Transport Mechanism B breakthrough report
    ├── theory_wave3_synthesis_zh.md           # Wave 3 pure-theory synthesis (Conjecture B, B_total, Comm, Transport)
    ├── blc_info_vs_bk_report.md               # 2,029-program BLC Information vs BK Complexity study
    ├── lambda2_litmus_and_lineage_report.md   # Λ_{≤2} binary switch (allAPP vs allLAPP) + Wave 4 lineage tracer
    ├── s1_to_s3_and_bflw_barrier_report.md    # S0→S3 compiler audit, BFLW red-team & STLC_k+fix phase transitions
    ├── architecture_guide_zh.md               # Deep BK math, compression, reduction & memory guide
    ├── pl_monograph_zh.md                     # Self-contained PL technical monograph
    ├── sprint19_synthesis_zh.md               # Sprint 19 6-track master synthesis
    ├── theory_wave2_breakthrough_zh.md        # Wave 2 theory report
    ├── theory_bounds_4tracks_zh.md            # Wave 1 4-track bounds report
    ├── rust_engines_v31_v21_report.md         # Rust v3.1 & LS10 v2.1 benchmark report
    └── figures/                               # 10 HiDPI architecture, theory & BLC statistical diagrams (PNG)
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Pure-F+ LS10 v0.3.5 (Persistent Deque + U256 + Zero-Slicing Transport)
cd engines/pure_fplus_ls10_rs
cargo test --release -- --test-threads=1

# AG98 Proto 6.1 (v0.3.1)
cd ../ag98_proto61_rs
cargo test --release -- --test-threads=1

# ΔK-Nets Baseline (arXiv:2505.20314v4)
cd ../deltanets_baseline_rs
cargo run --release -- smoke
```

### 2. Verify All 28 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `27` modules are 100% standalone (`Init`/`Std`-only); the 28th module (`RAMCostCertificate.lean`) bridges directly to `S8S10.PrefixCostCertificate` from [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (27 standalone modules; add -UpstreamS8S10Lib <path> for all 28/28)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_28.ps1
```
```bash
# Linux / macOS (27 standalone modules; set S8S10_UPSTREAM_LIB=<path> for all 28/28)
bash ./formalization/lean4/verify_all_28.sh
```

---

## Honest Boundaries & Remaining Open Frontier

We strictly separate `[机证]` (Lean 4 machine-checked), `[已证]` (mathematical proof), `[实测]` (verified measurement), `[证伪]` (counterexample), and `[开放]` (open):

1. **Formalization Scope**: All 28 Lean 4 modules verify physical step bounds ($T_{\mathrm{silent}} \le 14u$), 4-component RAM potential $\Psi$, 71-rule `Transport` certificate kernel soundness & linear verification cost, buffered persistent deque semantics, bidirectional `Apart` preservation + `rev` counterexample, live pure-kernel verification of real non-EAL execution traces ($\mathcal{C}_{\mathrm{v1}}$), communication & representation-independent `Model W3` pigeonhole bounds with `0` `sorry`, `0` custom axioms, and `0` `native_decide`. Full top-level 10-tag graph-rewriting-to-UTLC readback soundness is being completed upstream in [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).
2. **Complexity Boundaries**:
   - **Explicit eager schemes** ($\Delta$-Nets, explicit PL tables, Forest-DAGs): unconditionally $\Omega(2^{\Omega(u)})$ via `dist_k` `[已证 + 实测]`.
   - **Representation-independent `Model W3`** (pointer-free $O(1)$-word local state): unconditionally impossible on Pure-$F^+$ nets (`SnapshotCutWidthBounds.lean` `[机证]`); for pure closed UTLC, `HyperPermMulti_k` distributes $\Theta(k\log k)$ BK bits across `3k` edges while strict monotonicity forbids single-wire permutations, leaving $B=O(1)$-wire monotone subset-injection concentration `[开放]`.
   - **Mechanism B in practice**: `ls10_bk_rs_v35` breaks below $u^{1.3}$ ($\alpha = 1.21$ on `SqAltF0F1(1..5)`, $\alpha = 1.28$ on `Comm4_Sq(1..3)` through $2.87 \times 10^{47}$ bits, `trans_fb = 0`) `[实测]`.
   - **Remaining unconditional worst-case upper bound `[开放]`**: Proving universally across all closed UTLC reductions that (i) causal effective-branch total $B_{\mathrm{total}} = O(N \operatorname{polylog} N)$ (ruling out `BFLW`-style bilateral amplification without $\Omega(2^n)$ native steps) and (ii) `Transport` certificate size $\operatorname{CertSize}_{\mathcal P}(D_{\mathcal T}, Q_{\mathcal T}) = O(N \operatorname{polylog} N)$.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
