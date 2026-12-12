# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release v3.0)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **9-Page POPL-Style Paper Draft PDF (ZH):** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **6-Page Deep Architecture Guide PDF (ZH):** [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf) · **Latest Theory & Engineering Reports:** [Wave 4 Theory](./docs/theory_wave4_synthesis_zh.md) · [Rust v3.6](./docs/rust_ls10_v36_report.md) · [Multi-Core IN4IN](./docs/rust_in4in_multicore_report.md)

`s8s10-cdd101` (*Candidate 101*) is a research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

### Headline Highlights (v3.0)

- **Native Rust `Pure-F+` Engine `ls10_bk_rs_v36` (`engines/pure_fplus_ls10_rs`, `v0.3.6`, `0` external crates, `0` warnings, `21/21` tests, `0` leaks)**:
  - **Hybrid Arbitrary-Precision `BitLen` (`16 B`) + `-30%` Smaller `BitNode` (`112 B`) + `O(1)` `ZerosNode` + Symmetric Two-Ended Carry Deque + Universal Thompson T1/T2 Shift + Zero-Slicing Coinductive `Transport(L,X,Y,R)`** (`trans_fb == 0`, `0/250` forged 128-bit KR false positives):
    - **`SqAltF0F1(6)`** ($u=68{,}661$, **$1.035\times 10^{41}$ bits**): **halts natively in `1.651 s`** (`1.543 s` `None`), `T_BK/(u log₂² u) = 0.832`, OLS $\alpha = \mathbf{1.1960}$.
    - **`Comm4_Sq(3)`** ($u=98{,}337$, **$2.87\times 10^{47}$ bits**): **halts natively in `2.528 s`** (`2.02×` faster than same-session `v3.5`, `total_alloc_bits` cut **`6.12×`**), `T_BK/(u log₂² u) = 0.696`.
    - **`Comm4_Sq(4)`** (**$5.45\times 10^{182}$ bits, 183 decimal digits — $>10^{105}\times$ past `U256`**): passes `1,000,000` commits in `9.40 s` and `1,304,732` commits in `120.1 s` with **strictly decreasing `T_BK/(u log₂² u)` across `d=1..4` (`0.895 → 0.776 → 0.696 → 0.639`)**, OLS $\alpha = \mathbf{1.1621}$, `0` overflows, `0` leaks.
  - **Real-World Regressions**: **`1,197 / 1,197` (100% $\alpha$-eq!)** on `tests` (4T), **`532 / 532`** on `tests_eal` (`-4.6%` faster same-session vs `v3.5`, `100%` L0), **`+24.2%`** `#885` throughput, **`50 / 50 (100%)`** on `uni.blc` Tower-2, `Omega_100k` constant `8` live cells ($O(1)$).
- **Native Multi-Core Zero-`unsafe` Two-Layer "IN for IN" Rust Engine `in4in_fused_rs` (`engines/in4in_fused_rs`, `v0.1.0`, `0` external crates, `0` `unsafe`, `0` warnings, `6/6` tests)**:
  - Computes BK itself as a **strictly first-order, strongly normalizing, schedule-independent Layer-1 interaction net** (IO-combinator actor `MemoCell` + iterative atomic `ERA` RC reclamation + Thompson Forward Shift + `TransportLCP`, zero Meta-Meta-BK!).
  - **`148 / 148`** 13-schedule (`10` 1T + `1T/2T/4T`) exact bit-for-bit confluence with `100%` `leak_free = true` (`allocated == reclaimed`, `0` cert violations); **`Omega(100k)`** strict $O(1)$ space (`max_live_L0 = 12`, `max_live_MemoCells = 17..20`).
  - **Genuine Multi-Core Scaling**: **`2.30×`** single-term 4T speedup on `SqAltF0F1(5)` ($2.76\times 10^{21}$ b, `145.15 ms` unloaded), `RC2^40` in `3.29 ms` (beating monolithic `v3.5`), **`3.62×`** 4T on `tests_eal`, **`3.55×`** 4T on `tests`.
- **AG98 Mainline Engine (`engines/ag98_proto61_rs`, `v0.3.1`, `0` external crates)**:
  - **`1,196 / 1,197`** on `tests` (`11.03 s` 1T), **`532 / 532` in `5.77 ms` (100% Layer-0)** on `tests_eal`, **beats Tromp `nf.c` on `uni.blc` Tower-1 (`1,174–1,177 / 1,197`)**, `Omega_100k` in **`4` live cells**.
- **Unified 35-Module Zero-`sorry` Lean 4.24.0 Formalization (`formalization/lean4/`)**:
  - **35 modules / 42,160 lines / 1,748 public theorems (1,886 total)**, `Init`/`Std`-only (`34` standalone + `1` upstream bridge `RAMCostCertificate.lean`, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` `native_decide`; `170.6 s` clean offline build).
  - Newly added in v3.0 (7 modules, `10,558` lines, `427` public theorems):
    - `PolySatSoundnessAndAllLAPP` (`133` pub): `polysat_sound`, `polysat_conditional_polyram`, `no_apart_on_ann_when_no_dup_app`, and `single_dup_app_enables_apart_on_ann` polarity-flip phase boundary.
    - `Wave4AllLappPolyRAM` (`31` pub): `allLAPP_unconditional_polyram_via_slpeq` establishing unconditional `PolyRAM(n + u_allLAPP)` on the pure lazy `allLAPP` sub-machine.
    - `Wave4PolySatComplexity` (`22` pub, `0` `Classical.choice`): `finite_event_witness_implies_det_polyram` tying finite-event closure to deterministic `PolyRAM`.
    - `Wave4MonoInjBounds` (`44` pub): `monotone_subset_injection_in_F`, `single_wire_monoinj_kills_rep_independent_W3`, and `upRay1_blindness_obstruction`.
    - `SLPEqAndTransportBounds` (`89` pub): `s0_dynamic_polylog_implies_static_slpeq`, `bounded_offset_slpeq_strongly_linear`, `naive_transport_omega_g2_witness` + `PhaseShiftedCrossCut` $\Theta(g^2)$ barrier.
    - `S0WordWidthAndLengthBarrier` (`44` pub): `s0_equal_encodes_addslp_equal`, `compositional_summary_word_barrier`, `fermat_smooth_lcm_collision` breaking single-word modular hashing on binary `S0` (plus refutation of Gawrychowski SODA'18 §7 $\Omega(\log N)$ without `split`).
    - `SLPEqPITAndRecompressionBounds` (`64` pub): `bitsEqual_iff_polyEqual`, `adv_fools_cyclotomic_folding`, **Thue (1912) `thueMorse_overlapFree` & `thueMorse_cubeFree`**, unconditional `recompression_rounds_omega_logN`, and strict exponential-vs-linear separation `thueMorse_transport_linear_vs_recomp_rounds`.
- **9-Page Gimenez–Moser POPL'16-Style Paper Draft (`docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf`)**:
  - Self-contained two-column ACM/POPL-style monograph with 5 publication-grade vector figures (`docs/figures/fig1_s8s10_rules.*` .. `fig5_mechanism_b_scaling.*`), Markdown & Typst 0.14.2 sources, and full Sprint 23 / Wave 4 / Sprint 24 reports.

---

## Architecture & Scaling Overview

![S8S10 10-Tag Interaction Rules and Polarity Phase Boundary](./docs/figures/fig1_s8s10_rules.png)

![Two-Layer S8S10-IN4IN Homogeneous Interaction-Net Bookkeeping](./docs/figures/fig4_in4in_architecture.png)

![Mechanism B Scaling Through 5.45e182 Bits](./docs/figures/fig5_mechanism_b_scaling.png)

---

## Benchmark Summary

All tests are verified bit-for-bit against exact BLC $\alpha$-normal forms. Every Rust run deterministically verifies zero live leaks (`live_ropes == 0 && live_bits == 0 && live_bigs == 0`, or `allocated_memo_cells == reclaimed_memo_cells`).

| Engine / Reducer | `tests` (1,197)<br>1T / 4T | `tests_eal` (532)<br>Pass (Wall) | `uni.blc` Tower-2 (50)<br>Pass (4T) | `SqAltF0F1(6)` ($1.04\times 10^{41}$ b) | `Comm4_Sq(3)` ($2.87\times 10^{47}$ b) | `Comm4_Sq(4)` ($5.45\times 10^{182}$ b) | `Omega` (100k)<br>Live Cells |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.3.6`)** | **`1,196` / `1,197`** (100%) | **`532`** (`-4.6%` vs `v3.5`) | **`50 / 50`** | **`1.651 s`** ($\alpha=1.20$, `fb=0`) | **`2.528 s`** (`2.02×` vs `v3.5`) | **`1.30M u`** ($\alpha=1.16$, `T/(u lg²u)=0.639`) | **`8`** ($O(1)$) |
| **Multi-Core `in4in_fused_rs` (`v0.1.0`, `0 unsafe`)** | `148/148` 13-sched confluence | **`532`** (`3.62×` 4T) | — | `SqAlt(5)`: **`145 ms`** (`2.30×` 4T) | `Comm4(2)`: **`48.5 ms`** (`1.71×` 4T) | — | **`12` L0 / `17..20` Memo** |
| **AG98 `ag98_proto61_rs` (`v0.3.1`)** | **`1,196`** (`11.03 s`, T1 **`1,174+`**) | **`532`** (`5.77 ms`, 100% L0) | `35 / 50` (1T) | — | — | — | **`4`** ($O(1)$) |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `1,196` (`17.50 s`, `68.8%` unary) | `532` (`10 ms`, `67.8%` unary) | — | **TIMEOUT (`dist_5` $\Theta(9^k)$)** | **TIMEOUT** | **TIMEOUT** | `12` (`0` unary) |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.3.6 (Hybrid BitLen + ZerosNode + Deque + Transport, 0 deps)
│   ├── in4in_fused_rs/                        # Multi-core zero-unsafe native Rust Two-Layer S8S10-IN4IN v0.1.0 (0 deps)
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1 (0 deps)
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 35 unified zero-sorry Lean 4.24.0 modules (42,160 lines, 1,748 pub / 1,886 tot)
│       ├── verify_all_35.ps1                  # Windows one-command offline verifier
│       ├── verify_all_35.sh                   # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Upstream integration manifest
├── prototypes/
│   ├── in4in_unified_fused/                   # Python Two-Layer Fused S8S10-IN4IN reference
│   ├── in4in_pure_lafont/                     # 100% Pure Memo-Free Binary Lafont IN4IN separation explorer
│   ├── polysat_bk/                            # 100% Deterministic Three-Pillar Slow-Poly Saturation Engine
│   ├── bk_trace_replay/                       # Schedule-locked 6-backend BK Trace Replay Platform
│   ├── p3b_orbit_jump/                        # Pure-F trajectory + Pow orbit-jump
│   ├── symbolic_interval_tarjan/              # Symbolic affine intervals + contractPol + Tarjan rc==1
│   └── math_probes/                           # Causal copy-tax, Wave 2 P3b/DS/Tarjan, dist_k verifiers
└── docs/
    ├── The_Complexity_of_Optimal_Bookkeeping_zh.pdf  # 9-page POPL-style monograph PDF (ZH)
    ├── The_Complexity_of_Optimal_Bookkeeping_zh.md   # POPL-style monograph Markdown source
    ├── The_Complexity_of_Optimal_Bookkeeping_zh.typ  # POPL-style monograph Typst 0.14.2 source
    ├── S8S10_BK_Deep_Architecture_Guide.pdf          # 6-page publication-style architecture PDF (ZH)
    ├── rust_ls10_v36_report.md                       # Native Rust v3.6 Comm4_Sq(4) (5.45e182 bits) report
    ├── rust_in4in_multicore_report.md                # Native multi-core zero-unsafe IN4IN report
    ├── theory_wave4_synthesis_zh.md                  # Wave 4 pure-theory synthesis (allLAPP PolyRAM, PolySat, MonoInj)
    ├── unconditional_btotal_and_w3_report.md         # Absorbing-composition lemma, B_total & single-region W3 audit
    ├── sprint24_slp_eq_report.md                     # Historical SLP-EQ attack & PhaseShiftedCrossCut Θ(g²) barrier
    ├── sprint24_s0_wordwidth_report.md               # S0 dynamic strings without split, Add-SLP word-width & Fermat-smooth hash break
    ├── sprint24_pit_recomp_report.md                 # SLP-EQ PIT derandomization & Thue-Morse Ω(log N) recompression lower bound
    ├── sprint21b_22_synthesis_zh.md                  # Sprint 21B + 22 9-track master synthesis
    ├── sprint20_21_synthesis_zh.md                   # Sprint 20 + 21 10-track master synthesis
    ├── rust_ls10_v35_report.md                       # Rust v3.5 Deque + Transport report
    ├── theory_wave3_synthesis_zh.md                  # Wave 3 pure-theory synthesis
    ├── blc_info_vs_bk_report.md                      # 2,029-program BLC Information vs BK Complexity study
    ├── lambda2_litmus_and_lineage_report.md          # Λ_{≤2} binary switch (allAPP vs allLAPP) + Wave 4 lineage tracer
    ├── s1_to_s3_and_bflw_barrier_report.md           # S0→S3 compiler audit, BFLW red-team & STLC_k+fix phase transitions
    ├── architecture_guide_zh.md                      # Deep BK math, compression, reduction & memory guide
    ├── pl_monograph_zh.md                            # Self-contained PL technical monograph
    ├── sprint19_synthesis_zh.md                      # Sprint 19 6-track master synthesis
    ├── theory_wave2_breakthrough_zh.md               # Wave 2 theory report
    ├── theory_bounds_4tracks_zh.md                   # Wave 1 4-track bounds report
    ├── rust_engines_v31_v21_report.md                # Rust v3.1 & LS10 v2.1 benchmark report
    └── figures/                                      # 20 HiDPI/vector figures (10 PNG + 5 POPL PNG/SVG pairs)
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# Pure-F+ LS10 v0.3.6 (Hybrid Arbitrary BitLen + ZerosNode + Deque + Transport, 21/21 tests)
cd engines/pure_fplus_ls10_rs
cargo test --release -- --test-threads=1

# Multi-Core Zero-Unsafe Two-Layer IN4IN v0.1.0 (6/6 tests)
cd ../in4in_fused_rs
cargo test --release -- --test-threads=1

# AG98 Proto 6.1 (v0.3.1)
cd ../ag98_proto61_rs
cargo test --release -- --test-threads=1

# ΔK-Nets Baseline (arXiv:2505.20314v4)
cd ../deltanets_baseline_rs
cargo run --release -- smoke
```

### 2. Verify All 35 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `34` modules are 100% standalone (`Init`/`Std`-only); the 35th module (`RAMCostCertificate.lean`) bridges directly to `S8S10.PrefixCostCertificate` from [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (34 standalone modules; add -UpstreamS8S10Lib <path> for all 35/35)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_35.ps1
```
```bash
# Linux / macOS (34 standalone modules; set S8S10_UPSTREAM_LIB=<path> for all 35/35)
bash ./formalization/lean4/verify_all_35.sh
```

---

## Honest Boundaries & Remaining Open Frontier

We strictly separate `[机证]` (Lean 4 machine-checked), `[已证]` (mathematical proof), `[实测]` (verified measurement), `[证伪]` (counterexample), and `[开放]` (open):

1. **Formalization Scope**: All 35 Lean 4 modules (`42,160` lines, `1,748` public / `1,886` total theorems) verify physical step bounds ($T_{\mathrm{silent}} \le 14u$), 4-component RAM potential $\Psi$, 71-rule `Transport` certificate kernel soundness & linear verification cost, buffered persistent deque semantics, `allLAPP` unconditional `PolyRAM(n + u_allLAPP)` + single `dupPos >< app` polarity-flip breakdown, `PolySatBK` soundness & finite-event-witness `PolyRAM`, live pure-kernel verification of real non-EAL execution traces ($\mathcal{C}_{\mathrm{v1}}$), communication & representation-independent `Model W3` pigeonhole bounds + `MonoInj_k`, and compressed-string barriers (`S0`/`Add-SLP` word-width, Fermat-smooth hash break, Thue-Morse $\Omega(\log N)$ recompression lower bound vs `Transport` $O(g)$, `PhaseShiftedCrossCut` $\Theta(g^2)$) with `0` `sorry`, `0` custom axioms, and `0` `native_decide`. Full top-level 10-tag graph-rewriting-to-UTLC readback soundness is being completed upstream in [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).
2. **Complexity Boundaries**:
   - **Explicit eager schemes** ($\Delta$-Nets, explicit PL tables, Forest-DAGs): unconditionally $\Omega(2^{\Omega(u)})$ via `dist_k` `[已证 + 实测]`.
   - **Hardware primitive separation**: `Model W3 ⊊ Pure Memo-Free Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2)` `[机证 + 已证 + 实测]`.
   - **Pure lazy `allLAPP` sub-machine**: unconditional deterministic `PolyRAM(n + u_allLAPP)` `[机证]`.
   - **Full optimal sharing `allAPP` Mechanism B in practice**: `ls10_bk_rs_v36` holds strictly decreasing `T_BK/(u log₂² u) = 0.895 → 0.639` ($\alpha = 1.16$) through **$5.45 \times 10^{182}$ bits** (`trans_fb = 0`), while `PolySatBK` resolves `30,564 / 30,564` collisions deterministically `[实测]`.
   - **Remaining unconditional worst-case open frontier `[开放]`**: (i) proving universally across full `allAPP` UTLC reductions that $B_{\mathrm{total}} = O(N \operatorname{polylog} N)$ and $\operatorname{CertSize}_{\mathcal P}(D_{\mathcal T}, Q_{\mathcal T}) = O(N \operatorname{polylog} N)$ (ruling out `BFLW`-style bilateral amplification without $\Omega(2^n)$ native steps), and (ii) determining whether pure closed UTLC graphs with $dc > 0$ cycles can concentrate $\omega(\log u)$ distinguishable BK states onto a $B = O(1)$-edge cut.

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
