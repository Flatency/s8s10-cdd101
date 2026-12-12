# `s8s10-cdd101` — Local, Schedule-Independent Optimal $\lambda$-Reduction Bookkeeping (Candidate Release)

> **中文导读 / Chinese README:** [README.zh-CN.md](./README.zh-CN.md) · **Shareable 6-Page Architecture PDF (ZH):** [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf)

`s8s10-cdd101` (*Candidate 101*) is a staged research release of an **efficient, strictly local, schedule-independent optimal $\lambda$-reduction bookkeeping (BK) architecture** for the full untyped $\lambda$-calculus (**UTLC**) on polarized 10-tag interaction nets (**S8S10**: `lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`), developed on top of [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) and [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition).

### Headline Highlights

- **Two Zero-Dependency Native Rust Engines** (`0` external crates, `0` warnings, `0` failures, `live_ropes == 0 && live_bits == 0`):
  - **AG98 Mainline (`engines/ag98_proto61_rs`, `v0.3.1`)**: Ties Optiscope on `strong-reduction-tests` (**`1,196 / 1,197`**, `0` fail, `11.03 s` 1T), hits **`532 / 532` in `5.77 ms` (100% zero-BK Layer-0)** on `tests_eal`, **beats Tromp's `nf.c` (`1,170`) on `uni.blc` Tower-1 (`1,174–1,177 / 1,197`, `0` fail)**, solves the 3.30-trillion-bit coordinate killer `RC2^40_NOT_C2g` in **`0.316 ms` (`0` heap bits)**, and runs `Omega` (`100k` steps) in **`4` live cells (`0` ropes, `0` bits)**.
  - **Pure-$F^+$ Minimalist Backend (`engines/pure_fplus_ls10_rs`, `v0.2.1`)**: Half the guards (`6` vs `12`), `96 B` cells (`1.5` L1 cache lines), `72 B` ropes, **`1,196 / 1,197`** on `tests` across all 4 modes (including 100% strictly Lévy-optimal `--strict-opt`), **`532 / 532` in `5.88 ms`** on `tests_eal`, **`50 / 50 (100%!)` on `uni.blc` Tower-2** across all 4 configs (`6.59 s` 4T / `16.46 s` 1T `--strict-opt`), `G_15_100k` in **`132.4 ms`**, `C2^5` in **`164.4 ms`**, and `Omega` (`100k`) in **`8` live cells (`0` bits)**.
- **Unified 21-Module Zero-`sorry` Lean 4.24.0 Formalization** (`formalization/lean4/`):
  - **21 modules / 19,891 lines / 826 public theorems (914 total)**, `Init`/`Std`-only (`20` standalone + `1` upstream bridge `RAMCostCertificate.lean`, zero Mathlib dependency), `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms (`50.9 s` clean offline build).
  - Mechanizes the `(4, 6, 21)` absorbing-fusion potential ($T_{\mathrm{silent}} \le 14u$), exact dyadic interval & Pure-$F^+$ semantics, Tropical Bounding Box `(lo, ts, sh)` pruning, 10-tag demand-control transparency, `K=8` lock-free cache idempotency, Hyland–Ong parametricity (`Theorem F4`), `Always-Move-Dup` gauge invariance, 1-Bit `solo` & `DynClone` soundness guards, $\Delta$-Nets unpaired merge iff theorem (`0 ≤ l_B - l_A ≤ d`), CFP abelianization & Kirchhoff box-depth cohomology (`Theorem H1b` / `H2d`), `F-SLP` DPDA equivalence, `Model W3` impossibility (`Ω(u / log u)` words/node), `ts(w_beta) ≥ 2` BFLW separator, Sauer–Shelah cold-trie bounds, and P3b loop-stabilizer & torsion-free `Pow` orbit collapse.
- **Breakthrough Prototypes & Faithful $\Delta K$-Nets Baseline**:
  - `engines/deltanets_baseline_rs/`: Zero-dep native Rust implementation of Salvadori's $\Delta K$-Nets (`arXiv:2505.20314v4`) for apples-to-apples empirical comparison (`1,196 / 1,197` on `tests` in `17.50 s`, `0` unequal same-level hits across `45.07M` interactions, `68.8%` P1 / `95.4%` P2 unary replicator steps, $\Theta(9^k)$ blowup on `dist_k`).
  - `prototypes/p3b_orbit_jump/`: Pure-$F$ non-materializing trajectory + order-preserving `Pow(R, e)` orbit-jump prototype shattering `MultiQuery` (`u^{1.59} → u^{1.006}`, pure $\Theta(u)$) and `RC2^40_NOT_C2g` (`8.2×` speedup, `0` Jeż).
  - `prototypes/symbolic_interval_tarjan/`: Symbolic affine-interval macros + online `contractPol` (`-37.7%` RAM on Pure-Heavy `LS10 evo_1034`) + Tarjan path compression on `rc == 1` chains (`2.34×–4.44×` faster than `Single-Owner AVL`, flat amortized $O(1)$/query on sequential chains).

---

## Architecture Overview

![Dyadic BK Geometry and Lazy GCSafeRope](./docs/figures/fig1_dyadic_bk_geometry.png)

![Dual Exact Models, Tropical BBox, and 5-Stage Compression Pipeline](./docs/figures/fig4_math_and_compression_principles.png)

![Byte-Exact Memory Layout in Native Rust](./docs/figures/fig6_rust_v3_memory_layout_bytes.png)

---

## Benchmark Summary (`strong-reduction-tests`, 5s per-test timeout)

All tests are verified bit-for-bit against exact BLC $\alpha$-normal forms. Every run of our Rust engines deterministically verifies `live_ropes == 0 && live_bits == 0`.

| Engine / Reducer | `tests` (1,197)<br>Pass / TO / Fail | `tests_eal` (532)<br>Pass (Wall) | `uni.blc` Tower-1 (1,197)<br>Pass / TO / Fail | `uni.blc` Tower-2 (50)<br>Pass / TO / Fail | `dist_12` / `LS_btree(16)` | `Omega` (100k) Live Cells |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **AG98 `ag98_proto61_rs` (`v0.3.1`)** | **`1,196 / 1 / 0`** (`11.03 s` 1T) | **`532` (`5.77 ms`, 100% L0)** | **`1,174–1,177 / 23–20 / 0`** (1T, beats `nf.c`) | `35 / 15 / 0` (1T StrictOpt) | **`1.24 ms`** / **`1.10 ms`** | **`4`** (`0` ropes, `0` bits) |
| **Pure-$F^+$ `pure_fplus_ls10_rs` (`v0.2.1`)** | **`1,196 / 1 / 0`** (`15.02 s` 1T / `9.50 s` 4T StrictOpt) | **`532` (`5.88 ms`, 100% L0)** | **`1,114 / 83 / 0`** (4T) | **`50 / 50 (100%!)`** (`6.59 s` 4T / `16.46 s` 1T StrictOpt) | **`< 1 ms`** / **`< 1 ms`** | **`8`** (`0` bits) |
| **$\Delta K$-Nets (`deltanets_baseline_rs`, Rust)** | `1,196 / 1 / 0` (`17.50 s` 1T, `68.8%` unary) | `532` (`10 ms`, `67.8%` unary) | LO-sensitive on `Y` (`52×–308×` BK/β) | — | **TIMEOUT at `dist_5` & `LS_btree(8)`** ($\Theta(9^k)$) | `12` (`0` unary) |
| Optiscope *(SRT README)* | `1,196 / 1 / 0` | `532` | `?` | — | — | — |
| Tromp `AIT/nf.c` *(SRT README)* | `1,197 / 0 / 0` | — | `1,170 / 27 / 0` | — | — | — |

---

## Repository Structure

```text
s8s10-cdd101/
├── README.md                                  # English overview (this file)
├── README.zh-CN.md                            # Complete Chinese overview
├── engines/
│   ├── ag98_proto61_rs/                       # AG98 Proto 6.1 native Rust v0.3.1 (0 deps)
│   ├── pure_fplus_ls10_rs/                    # Pure-F+ LS10 native Rust v0.2.1 (0 deps)
│   └── deltanets_baseline_rs/                 # Faithful ΔK-Nets (arXiv:2505.20314v4) Rust baseline
├── formalization/
│   └── lean4/
│       ├── lean_pkg/                          # 21 unified zero-sorry Lean 4.24.0 modules
│       ├── verify_all_21.ps1                  # Windows one-command offline verifier
│       ├── verify_all_21.sh                   # Linux/macOS one-command offline verifier
│       └── TRACK_A_UNIFIED_MANIFEST.md        # Upstream integration manifest
├── prototypes/
│   ├── p3b_orbit_jump/                        # Pure-F trajectory + Pow orbit-jump (Track 19A)
│   ├── symbolic_interval_tarjan/              # Symbolic affine intervals + contractPol + Tarjan (Track 19B)
│   └── math_probes/                           # Causal copy-tax, Wave 2 P3b/DS/Tarjan, dist_k verifiers
└── docs/
    ├── S8S10_BK_Deep_Architecture_Guide.pdf   # 6-page publication-style architecture PDF (ZH)
    ├── architecture_guide_zh.md               # Deep BK math, compression, reduction & memory guide
    ├── pl_monograph_zh.md                     # Self-contained PL technical monograph
    ├── sprint19_synthesis_zh.md               # Sprint 19 6-track master synthesis
    ├── theory_wave2_breakthrough_zh.md        # EAL vs UTLC & P3b / DS / Tarjan theory report
    ├── theory_bounds_4tracks_zh.md            # Info theory, Bennett logical depth & model hierarchy
    ├── rust_engines_v31_v21_report.md         # Complete Rust v3.1 & LS10 v2.1 benchmark report
    └── figures/                               # 6 HiDPI architecture & theory diagrams (PNG)
```

---

## Quick Reproduction

### 1. Build & Test Native Rust Engines (Zero External Crates)
```bash
# AG98 Proto 6.1 (v0.3.1)
cd engines/ag98_proto61_rs
cargo test --release -- --test-threads=1

# Pure-F+ LS10 (v0.2.1)
cd ../pure_fplus_ls10_rs
cargo test --release -- --test-threads=1

# ΔK-Nets Baseline (arXiv:2505.20314v4)
cd ../deltanets_baseline_rs
cargo run --release -- smoke
cargo run --release -- killers
```

To run the full [marvinborner/strong-reduction-tests](https://github.com/marvinborner/strong-reduction-tests) suite (clone it separately to `<SRT_DIR>`):
```bash
# AG98 v0.3.1: tests + tests_eal + uni.blc Tower-1
./engines/ag98_proto61_rs/target/release/s8s10_bk_rs_v31 --suites-dir <SRT_DIR> --mem-layout --tests --tests-eal --threads 1 --timeout 5
./engines/ag98_proto61_rs/target/release/s8s10_bk_rs_v31 --suites-dir <SRT_DIR> --tower --threads 1 --timeout 5

# Pure-F+ LS10 v0.2.1: tests + Tower-2 (50/50!)
./engines/pure_fplus_ls10_rs/target/release/ls10_bk_rs_v21 --suites-dir <SRT_DIR> --mem-layout --tests --tests-eal --threads 1 --timeout 5
./engines/pure_fplus_ls10_rs/target/release/ls10_bk_rs_v21 --suites-dir <SRT_DIR> --tower2 --limit 50 --threads 4 --timeout 5
```

### 2. Verify All 21 Zero-`sorry` Lean 4.24.0 Modules (Offline)
Requires Lean `v4.24.0` (no Mathlib, no network access). `20` modules are 100% standalone (`Init`/`Std`-only); the 21st module (`RAMCostCertificate.lean`) bridges directly to `S8S10.PrefixCostCertificate` from [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition):
```powershell
# Windows PowerShell (20 standalone modules; add -UpstreamS8S10Lib <path> for all 21/21)
powershell -NoProfile -ExecutionPolicy Bypass -File .\formalization\lean4\verify_all_21.ps1
```
```bash
# Linux / macOS (20 standalone modules; set S8S10_UPSTREAM_LIB=<path> for all 21/21)
bash ./formalization/lean4/verify_all_21.sh
```

---

## Honest Boundaries & Open Theoretical Frontier

We maintain a strict separation between machine-checked theorems (`[机证]`), mathematical proofs (`[已证]`), empirical measurements (`[实测]`), refutations (`[证伪]`), and open conjectures (`[开放]`):

1. **Formalization Scope**: All 21 Lean 4 modules verify physical step bounds ($T_{\mathrm{silent}} \le 14u$), algebraic & dyadic semantics, optimization guards, complexity model separations, and information-theoretic bounds with `0` `sorry` and `0` custom axioms. Full end-to-end 10-tag graph-rewriting-to-UTLC readback soundness is currently verified empirically across 8,000+ exact BLC $\alpha$-NF reductions and multi-schedule lockstep tests, and is not yet stitched into a single top-level Lean theorem.
2. **Worst-Case RAM Complexity**:
   - **Explicit eager schemes** (including $\Delta$-Nets unary replicators, explicit PL tables, and hash-consed Forest-DAGs) are unconditionally refuted ($\Omega(2^{\Omega(u)})$ via `dist_k`).
   - **Pointer-free fixed-word `Model W3`** is unconditionally refuted in Lean 4 ($\Omega(u / \log u)$ words/node via `RC2^k_NOT_C2g`).
   - **Stratified / EAL / `dup_comm == 0` terms** are unconditionally $O(n + u)$; **Mechanism A** killers (`dist_k`, `unsafe_LS_btree`, `RC2^k`, `MultiQuery`) collapse under `P3b` + `Tarjan` to $O(n+u)$–$O((n+u)\,\alpha(n+u))$ / $O(u \log u)$.
   - **Two Remaining Deterministic Open Frontiers (`[开放]`)**: (i) **Conjecture D3-B** (`cBr ≤ 2` globally across all $\lambda$-reachable nets; `0 / 1,309` adversarial UTLC violations so far, with `ts(w_beta) ≥ 2` blocking BFLW's `bbox=(0,1,0)` mechanized in Lean 4); and (ii) **Deterministic Mechanism B** (`SqAltF0F1` / `Comm4_Sq` aperiodic balanced squaring trees — reduced `51.6×` to $O(u \log^2 u)$ by post-eval 128-bit Karp-Rabin `P3b-KR`, while deterministic zero-error equality currently stays at $\approx O(u^{1.77})$).

---

## License / Copyright Notice

**All Rights Reserved.** This repository is published as a research candidate (`s8s10-cdd101`) for academic communication and peer review. No open-source license is currently granted.
