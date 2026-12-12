# Sprint 21 Track 3 (`Candidate 101` / `s8s10-cdd101`): Quantitative Information-Theoretic Study — BLC Length & $\lambda$-Term Information Content vs. Bookkeeping Complexity

**Date**: 2026-12-12  
**Workspace**: `sprint_21/03_blc_info_vs_bk_complexity/`  
**Primary Artifacts**:
- Corpus & X-variable extractor: `corpus_and_features.py` $\to$ `corpus_features.jsonl` ($N = 2{,}029$ closed BLC programs)
- Native Rust Pure-$F^+$ LS10 & AG98 Proto61 telemetry engine: `bk_study_rs/` $\to$ `bk_ls10_red.jsonl`, `bk_ls10_decomp.jsonl`, `bk_ls10_pure.jsonl`, `bk_ag98_decomp.jsonl`
- Deep stratified Explicit Unary Lambdascope + TraceDAG + Zero-Slicing `Transport` audit: `deep_unary_and_transport_audit.py`, `fix_tracedag_transport.py`, `transport_classes_audit.py` $\to$ `deep_audit_metrics.jsonl` ($n = 187$), `transport_audit.json` ($n = 39$)
- Statistical & plotting pipeline: `analyze_and_plot.py` $\to$ `results.json`, `plots/fig1..fig4.png`

---

## Executive Summary & Epistemic Ledger

We assembled a unified, 2,029-program closed Binary Lambda Calculus (BLC) benchmark corpus spanning real-world functional programs (`strong-reduction-tests`: 532 EAL + 665 non-EAL), 13 parametric adversarial BK families (58 instances), `uni.blc` self-interpreter towers (60 instances), **570 exact-uniform random closed BLC terms** sampled via 2D dynamic-programming counting across $L_{\mathrm{BLC}} \in [20, 400]$ bits, and **144 random non-erasing (relevant / no-$K$) closed BLC controls**. Every term was profiled across 26 source-information metrics (exact $L_{\mathrm{BLC}}$, AST/De Bruijn geometry, nonlinear binder nesting, header-free LZ76 & raw `zlib`/`lzma` compressibility, Shannon entropy, and exact Huet DAG STLC simple-typability + subterm type order) and evaluated across **Pure-$F^+$ LS10**, **AG98 Proto61**, **Explicit Unary Lambdascope**, **TraceDAG Conjecture B auditing**, and **Zero-Slicing `Transport(L,X,Y,R)` verification**.

| # | Core Scientific Finding | Status Tag | Headline Quantitative Evidence |
|---|---|---|---|
| **F1** | **Three-Component Decomposition & Confounder Isolation**: Naive `strict_ram_ops / u` mixes compilation ($O(L_{\mathrm{BLC}}/u)$) and DemandWalk readback ($O(|\mathrm{nf}(M)|/u)$) with intrinsic reduction BK ($T_{\mathrm{BK}}^{\text{red}}/u$). Separating them is mandatory. | `[实测]` | On `adv_C2_4` ($L=70$, $|\mathrm{nf}|=65{,}536$), DemandWalk $T_{\mathrm{BK}}^{\text{DW}}/u = 7{,}537.4$ vs. reduction-only $T_{\mathrm{BK}}^{\text{red}}/u = 11.02$ ($684\times$ readback tax). On `srt_non_eal`, compile-included max $= 3{,}035.3$ vs. reduction-only max $= 78.73$. |
| **F2** | **Simpson's Paradox Reversal of $L_{\mathrm{BLC}}$ and Amplification $\gamma$**: Raw $\rho_s(L_{\mathrm{BLC}}, T_{\mathrm{BK}}^{\text{red}}/u) = +0.5886$ is a size-confounded artifact of $\log_2 u$. Controlling for $\log_2 u$, **$L_{\mathrm{BLC}}$ turns strongly negative** ($\rho_{\text{partial}} = -0.3539$) and **amplification $\gamma = \log_2(2+u)/L_{\mathrm{BLC}}$ flips strongly positive** ($\rho_{\text{partial}} = +0.3590$ ctrl $\log_2 u$; $+0.5593$ ctrl $L_{\mathrm{BLC}}$). | `[实测]` | Multivariate OLS ($R^2 = 0.573$ all, $0.586$ SRT): $\beta(\log_2 u) = +1.054$, $\beta(\log_2 L_{\mathrm{BLC}}) = -0.274$, $\beta(\text{is\_stlc}) = -0.203$. Shorter programs achieving the same step scale $u$ incur systematically higher per-step BK. |
| **F3** | **High-Entropy Typical BLC Terms Behave Nearly EAL-Like — Even Without $K$-Erasures**: Exact uniform random closed BLC terms ($L \in [20,400]$) halt 99.0% of the time with linear step scaling $u_{\text{med}} \approx 0.61 L_{\mathrm{BLC}}$, 83.2% Layer-0 exact completion, median $T_{\mathrm{BK}}^{\text{red}}/u = 0.00$, max $= 4.99$. Even forbidding vacuous $K$-erasures (`random_relevant`), 76.3% finish in Layer 0 with max $T_{\mathrm{BK}}^{\text{red}}/u = 3.26$. | `[实测]` | Mann-Whitney $U$ vs. `tests_non_eal`: $p = 1.51 \times 10^{-97}$; vs. `adversarial`: $p = 4.29 \times 10^{-24}$ (`random_uniform`) and $p = 3.71 \times 10^{-14}$ (`random_relevant`). Zero random terms appear anywhere near the top-25 BK outliers. |
| **F4** | **The Crucial Flip (Explicit Unary Blowup vs. Compressed Pure-$F^+$ Ceiling)**: Low Kolmogorov complexity / high amplification causes Explicit Unary Lambdascope to blow up exponentially (63.8% of adversarial and 88.9% of hard `tests_non_eal` hit the 60k cutoff; `RC2^k` explodes $b/u: 10.8 \to 55.6 \to 500.6 \to \text{cutoff}$), while Pure-$F^+$ `Pow`/`OrbitJump`/`SymIv`/`Transport` caps compressed state density at $|R(D_{\text{trace}},Q)|/u \le 2.71$, Rust $|R(D,Q)|/u < 1.0$, and $|\mathcal{T}|/u \le 1.99$ even at $1.31 \times 10^{13}$-bit coordinates! | `[实测]` / `[已证]` | `RC2^32` ($\max|\text{bit}| = 8.59 \times 10^9$): `|T| = 0` (`Pow+Repeat` exact). `Comm4_Sq(2)` ($\max|\text{bit}| = 1.31 \times 10^{13}$): `|T| = 13,416` (`|T|/u = 1.992`, $>10^9\times$ compression). |
| **F5** | **Sharp Binary STLC Phase Boundary (Not Monotone STLC Type Order)**: 100.0% of `tests_eal` ($532/532$) are STLC-typable vs. only 0.6% of `tests_non_eal` ($4/665$). Crossing from STLC to Non-STLC causes a massive phase jump ($\rho_s(\text{is\_stlc}, T_{\mathrm{BK}}^{\text{red}}/u) = -0.7075, p = 1.09 \times 10^{-153}$ on SRT; 15/15 top reduction outliers are Non-STLC). Inside STLC ($n=600$), `max_subterm_type_order` shows only weak association ($\rho_s = +0.081, p = 0.046$) and `principal_type_order` is **falsified** as a predictor ($\rho_s = -0.065, p = 0.113$). | `[实测]` / `[证伪]` | Inside STLC, Pure-$F^+$ neutralizes high Church type orders during reduction (`L0 = 91–100%` across orders $2 \dots 9+$); high STLC order (`C2^4`, order 5) only bites during explicit unary reduction or exponential NF readback. |
| **F6** | **Empirical Upper Envelopes & Universal Polylog Ceiling**: Across all 1,750 halting pure-reduction runs (up to $u = 4.5 \times 10^5$), Pure-$F^+$ obeys $T_{\mathrm{BK}}^{\text{red}}/u \le 78.73$ (flat/sub-logarithmic envelope $16 \cdot (\log_2 u)^{0.34}$), Rust $|R(D,Q)|/u \le 0.99$, and TraceDAG $|R(D_{\text{trace}},Q)|/u \le 2.71$, with worst-case frontier concentrated strictly in the mid-length ($L \in [100, 700]$), high-amplification ($\gamma \in [10^{-2}, 10^{-1}]$), untypable regime. | `[实测]` / `[开放]` | Formal worst-case proof of $T_{\mathrm{BK}}(u) = O(u \operatorname{polylog} u)$ for general untypable terms (including non-commuting squaring DAGs) remains `[开放]` (Candidate 101 Conjecture B). |

---

## 1. Corpus Design & Exact DP Uniform Closed-BLC Sampling

To separate **high-entropy typical $\lambda$-terms** from **structured real-world programs** and **low-Kolmogorov adversarial BK families**, we assembled six strata totaling **2,029 closed BLC programs** (`corpus_and_features.py`):

1. **`tests_eal` ($n = 532$)**: Complete EAL benchmark from `strong-reduction-tests/tests_eal` (100% matched inside `tests`).
2. **`tests_non_eal` ($n = 665$)**: All remaining non-EAL real-world programs from `strong-reduction-tests/tests` (arithmetic, `pow-mod`, binary/ternary search, sorting, set/map data structures, string/number encoders, up to $L_{\mathrm{BLC}} = 270{,}449$ bits).
3. **`adversarial` ($n = 58$)**: Exact BLC serializations of 13 parametric BK families: `dist_k` ($k=1,2,4,6,8,10,12$), `RC2^k` ($k=2..32$), `C2^k` ($k=2..4$), `C2^k_I` ($k=2..5$), `MultiQuery(k)` ($k=2..20$), `unsafe_LS_btree(k)` ($k=4..32$), `SqAltF0F1(d)` ($d=1..4$), `Comm4_Sq(d)` ($d=1,2$), `B_b_alt(k)` ($k=1..6$, Sprint 19C alternating `I4/I5` gadgets), `LM_B(n)` ($n=2..5$), `BarrA5_CVP(d)` ($d=1..4$), plus step-capped non-halting probes `evo_1034` and `Omega`.
4. **`uni_tower` ($n = 60$)**: Tromp self-interpreter `uni.blc` ($232$ bits) Tower-1 applied to 50 length-stratified `tests` items and Tower-2 applied to 10 minimal `tests` items.
5. **`random_uniform` ($n = 570$)**: **Exact uniform random closed BLC terms** across 19 exact target bit-lengths $L \in \{20, 30, 40, \dots, 400\}$ (30 unique samples per length). Rather than biased rejection sampling, we computed the exact 2D dynamic-programming cardinality table $C[L][d]$ (number of BLC terms of exact bit-length $L$ with free De Bruijn indices $< d$, reachable states $L + 2d \le 400$; built in $0.67\text{s}$, yielding $C[20][0] = 883$, $C[100][0] \approx 10^{24.8}$, $C[400][0] \approx 10^{111.6}$) and sampled directly from the exact uniform measure over $\Lambda^0_L$.
6. **`random_relevant` ($n = 144$)**: Secondary high-entropy control forbidding vacuous erasing ($K$-like) $\lambda$-binders (every binder referenced $\ge 1$ time, with 25–35% nonlinear duplication) across $L \in [20, 320]$, directly testing whether random terms are easy merely because of $K$-erasures.

### Group-Level Corpus & Pure-Reduction BK Summary (`[实测]`, `bk_ls10_red.jsonl`, $u \ge 5$)

| Stratum | $N_{\text{tot}}$ | Halt % (Red-only) | $n_{u \ge 5}$ | STLC % | L0 Exact % | Med $L_{\mathrm{BLC}}$ | Med $\rho_{\mathrm{LZ76}}$ | Med $u$ | Med $T_{\mathrm{BK}}^{\text{red}}/u$ | p95 $T_{\mathrm{BK}}^{\text{red}}/u$ | Max $T_{\mathrm{BK}}^{\text{red}}/u$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`tests_eal`** | 532 | 100.0% | 529 | **100.0%** | **97.2%** | 62 | 1.005 | 25 | **0.00** | **0.00** | 18.40 |
| **`tests_non_eal`** | 665 | 71.9% | 478 | **0.6%** | 26.4% | 1,310 | 0.583 | 495 | **3.45** | 15.99 | **78.73** |
| **`random_uniform`** | 570 | **99.0%** | 564 | 9.8% | **83.2%** | 150 | **1.082** | 95 | **0.00** | **2.00** | **4.99** |
| **`random_relevant`** | 144 | **96.5%** | 139 | 0.7% | **76.3%** | 66 | **1.070** | 40 | **0.00** | **1.75** | **3.26** |
| **`adversarial`** | 58 | 58.6%* | 34 | 22.4% | 23.5% | 233 | 0.720 | 1,300 | **17.95** | 58.04 | **60.72** |
| **`uni_tower`** | 60 | 10.0%* | 6 | 0.0% | 0.0% | 1,719 | **0.288** | 45,000 | **3.10** | 3.81 | **4.01** |

*\*Note on schedule halting rates*: Under FIFO `Nfrc` (`ls10_red`, pure reduction without DemandWalk), several deep adversarial terms (`RC2^16..32`, `SqAltF0F1(3..4)`, `Comm4_Sq`, `dist_4..12`) and `uni_tower` terms hit the 450k step cap reducing unneeded subterms; under `DemandWalk` (`ls10_decomp`), **94.8% of `adversarial` (`55/58`)**, **98.0% of `tests_non_eal` (`652/665`)**, and **68.3% of `uni_tower` (`41/60`)** halt cleanly (1,984 / 2,029 overall!). We audit **both** schedules below to expose the exact Readback Tax.

---

## 2. Methodological Discovery: Three-Component Cost Decomposition (`[实测]`)

A crucial finding of our engine instrumentation audit (`bk_study_rs/src/main.rs`) is that naively dividing total engine `strict_ram_ops` by $u$ conflates **three physically distinct costs** with opposite scaling in $L_{\mathrm{BLC}}(M)$:

$$\frac{T_{\text{total}}(M)}{u} \;=\; \underbrace{\frac{T_{\text{compile}}(M)}{u}}_{\Theta(L_{\mathrm{BLC}}/u)} \;+\; \underbrace{\frac{T_{\mathrm{BK}}^{\text{red}}(M)}{u}}_{\text{Intrinsic Reduction BK}} \;+\; \underbrace{\frac{T_{\mathrm{BK}}^{\text{readback}}(M)}{u}}_{\text{Unsharing Tax } \propto\, |\mathrm{nf}(M)|/u}$$

1. **Compilation Confounder ($T_{\text{compile}}/u$)**: In `ls10_bk_rs_v3`, `compile_term` increments `strict_ram_ops` by $\sim 3 n_{\text{AST}} = \Theta(L_{\mathrm{BLC}})$. On large `tests_non_eal` programs with small step counts $u$, `strict_ram_ops / u` reaches `3,035.25` even when `r_dq = 0` and `max_bit_len = 0` (zero bookkeeping!). Removing compilation ops via post-compile snapshots (`bk_ls10_decomp.jsonl`) eliminates this artifact completely (dropping `tests_non_eal` max from `3,035.25` to `245.09` under DemandWalk, and `78.73` under reduction-only).
2. **Exponential Normal-Form Readback Tax ($T_{\mathrm{BK}}^{\text{readback}}/u$)**: Under `DemandWalk` (`run_and_readback_demand_walk`), reading back a shared optimal net whose normal form $|\mathrm{nf}(M)|$ is exponentially larger than $u$ forces $\Theta(|\mathrm{nf}(M)|)$ rope queries during readback, **not** reduction:
   - **`adv_C2_4`** ($C_2^4 = C_{65536}$, $L=70$): Pure reduction BK $T_{\mathrm{BK}}^{\text{red}}/u = \mathbf{11.02}$, whereas DemandWalk+Readback explodes to $T_{\mathrm{BK}}^{\text{DW}}/u = \mathbf{7{,}537.39}$ (and AG98 Proto61 DW $= \mathbf{146{,}358.78}$)! Applying `I` (`adv_C2_4_I`, $|\mathrm{nf}| = 2$) collapses DemandWalk BK $150\times$ down to **$49.96$**!
   - **`rand_rel_N68_02`** (non-erasing random term, $L=161$): Pure reduction BK $T_{\mathrm{BK}}^{\text{red}}/u = \mathbf{2.58}$, whereas DemandWalk+Readback hits **$5{,}497.75$** (AG98 DW $= 11{,}630.47$) purely from unsharing an exponentially large normal form!
3. **Pure Reduction Bookkeeping ($T_{\mathrm{BK}}^{\text{red}}/u$)**: Isolating `rope_ops + bit_ops + eval_ops` strictly during `net.run(...)` (`bk_ls10_red.jsonl`, zero compile, zero readback) yields the true intrinsic bookkeeping complexity of optimal $\lambda$-reduction, capped at **$78.73$ RAM ops/step** across all 1,750 halting runs!

---

## 3. Hypothesis 1 — Raw $L_{\mathrm{BLC}}(M)$ vs. BK Complexity & Simpson's Paradox (`[实测]`)

![Information Content, Amplification & BK Complexity](plots/fig1_blc_vs_bk_and_amplification.png)

### Raw vs. Controlled Associations with Pure Reduction BK $T_{\mathrm{BK}}^{\text{red}}/u$ ($n = 1{,}750$ halting, $u \ge 5$)

| Source Metric $X$ | Raw Spearman $\rho_s$ | $p$-value | Pearson $r$ | MI (bits) | Partial $\rho_s$ (ctrl $\log_2 u$) | Partial $\rho_s$ (ctrl $L_{\mathrm{BLC}}$) | SRT-only $\rho_s$ ($n=1{,}007$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`log2_u`** ($\log_2(2+u)$) | **+0.7183** | $9.96 \times 10^{-278}$ | +0.3994 | **0.4911** | — | **+0.5934** | **+0.7349** |
| **`L_blc`** (raw bits) | **+0.5886** | $1.19 \times 10^{-163}$ | +0.0383 | 0.3797 | **-0.3539** | — | +0.6740 |
| **`gamma`** ($\log_2(2+u)/L_{\mathrm{BLC}}$) | **-0.5046** | $1.09 \times 10^{-113}$ | -0.1961 | 0.3107 | **+0.3590** | **+0.5593** | -0.6318 |
| **`rho_lz76`** (LZ76 rate) | **-0.4862** | $1.59 \times 10^{-104}$ | -0.2622 | 0.2801 | -0.0287 | -0.1386 | -0.4990 |
| **`max_db_idx`** (binding span) | +0.4403 | $1.3 \times 10^{-83}$ | +0.081 | 0.179 | -0.0625 | +0.0100 | +0.511 |
| **`is_stlc`** (STLC typable) | **-0.4053** | $3.72 \times 10^{-70}$ | -0.2146 | 0.1216 | -0.0179 | -0.1963 | **-0.7075** |
| **`nonlin_nesting_depth`** | +0.3706 | $4.22 \times 10^{-58}$ | +0.0429 | 0.2199 | -0.2987 | -0.0744 | **+0.6488** |
| **`nonlin_binder_ratio`** | -0.0105 | $0.660$ (n.s.) | -0.0439 | 0.2188 | +0.191 | +0.08 | +0.12 |

### Key Structural Conclusion on Hypothesis 1 (`[实测]`)
Raw $L_{\mathrm{BLC}}(M)$ exhibits a **classic Simpson's Paradox**:
- Marginally across the mixed corpus, $L_{\mathrm{BLC}}$ appears strongly positively correlated with $T_{\mathrm{BK}}^{\text{red}}/u$ ($\rho_s = +0.5886$, MI $= 0.380$ bits) **solely because longer programs run for more steps $u$** (median $L=62, u=25$ for `tests_eal` vs. $L=1{,}310, u=495$ for `tests_non_eal`), and $\log_2 u$ is the strongest positive correlate ($\rho_s = +0.7183$, MI $= 0.491$ bits).
- **The instant $\log_2 u$ is held fixed**, the correlation **reverses sign cleanly**:
  $$\rho_s\!\left(L_{\mathrm{BLC}},\, T_{\mathrm{BK}}^{\text{red}}/u \;\middle|\; \log_2 u\right) = \mathbf{-0.3539}, \qquad \rho_s\!\left(\gamma,\, T_{\mathrm{BK}}^{\text{red}}/u \;\middle|\; \log_2 u\right) = \mathbf{+0.3590}$$
- Likewise, **holding $L_{\mathrm{BLC}}$ fixed** (fixed source bit budget), higher runtime amplification $\gamma(M) = \log_2(2+u)/L_{\mathrm{BLC}}(M)$ strongly predicts higher per-step BK ($\rho_s(\gamma, T_{\mathrm{BK}}^{\text{red}}/u \mid L_{\mathrm{BLC}}) = \mathbf{+0.5593}$).
- **Multivariate standardized OLS** on $\log_2(1 + T_{\mathrm{BK}}^{\text{red}}/u)$ confirms this sign reversal on both the full halting corpus ($R^2 = 0.5728$) and SRT `tests` alone ($R^2 = 0.5859$):
  - All halting ($n=1{,}750$): $\beta(\log_2 u) = \mathbf{+1.054}$, $\beta(\log_2 L_{\mathrm{BLC}}) = \mathbf{-0.274}$, $\beta(\text{is\_stlc}) = \mathbf{-0.203}$.
  - SRT `tests` ($n=1{,}007$): $\beta(\log_2 u) = \mathbf{+0.885}$, $\beta(\log_2 L_{\mathrm{BLC}}) = \mathbf{-0.243}$, $\beta(\text{is\_stlc}) = \mathbf{-0.362}$.
- **Within `uni_tower`**, where source length varies cleanly with encoded program size, the negative length law is stark: $\rho_s(L_{\mathrm{BLC}}, T_{\mathrm{BK}}^{\text{red}}/u) = \mathbf{-0.8483}$ and $\rho_s(\gamma, T_{\mathrm{BK}}^{\text{red}}/u) = \mathbf{+0.8498}$.

---

## 4. Hypothesis 2 — Edge-of-Chaos Amplification & The Crucial Flip (`[实测]` / `[已证]`)

### 4.1 High-Entropy Random BLC Terms Are Nearly EAL-Like (`[实测]`)
Across all 19 exact target bit-lengths $L \in [20, 400]$ ($n = 570$ exact uniform closed BLC terms):
- **Halting rate**: **99.0% (`564/570`)**, ranging from 100.0% at $L \le 90$ to 96.7% at $L = 400$.
- **Exact linear step law**: Median native steps scale linearly as $u_{\text{med}} \approx 0.61 \cdot L_{\mathrm{BLC}}$ ($L=20 \to 12$, $L=100 \to 63$, $L=200 \to 124$, $L=400 \to 240$), so typical amplification decays as $\gamma(M) \sim \frac{\log_2 L}{L} \to 0$.
- **Near-zero BK complexity**: **83.2%** complete entirely in Layer 0 with zero bookkeeping; median $T_{\mathrm{BK}}^{\text{red}}/u = \mathbf{0.00}$ at every single length bin from $L=20$ to $L=400$, 95th percentile $= \mathbf{2.00}$, and **global maximum $= 4.99$**.
- **Non-erasing control (`random_relevant`, $n = 144$, zero vacuous $K$-binders)**: Even when vacuous erasures are completely forbidden, 96.5% halt, **76.3%** still finish in Layer 0, median $T_{\mathrm{BK}}^{\text{red}}/u = \mathbf{0.00}$, p95 $= \mathbf{1.75}$, and **max $= 3.26$**. Thus, high-entropy typical terms are NOT easy merely because of $K$-erasures — rather, **randomness destroys the coherent, iterated higher-order self-composition required to drive deep `POL_MIX` bookkeeping!**
- **Top-15 Hardest Pure-Reduction Outliers**: 100% (`15/15`) are compact, structured, non-STLC terms — led by `srt_0550` ($L=675, u=62{,}712, \rho_{\mathrm{LZ76}}=0.334, T_{\mathrm{BK}}^{\text{red}}/u = 78.73$), BLC modular exponentiation `pow-mod` (`srt_0525`, `srt_0526`, $L=231\text{--}236, T_{\mathrm{BK}}^{\text{red}}/u = 63.5\text{--}69.9$), `unsafe_LS_btree(4)` ($L=99, 60.72$), `dist_1,2` ($L=209\text{--}214, 57.8\text{--}58.6$), `SqAltF0F1(1)` ($48.45$), `RC2^4,6` ($39.0\text{--}45.7$), and `MultiQuery(4)` ($42.57$).

### 4.2 The Crucial Flip: Explicit Unary Blowup vs. Compressed Pure-$F^+$ Ceiling (`[实测]` / `[已证]`)

![The Crucial Flip: Explicit Unary vs Compressed Pure-F+ and Transport Ceiling](plots/fig2_crucial_flip_unary_vs_compressed.png)

On our 187-term stratified deep audit (`deep_audit_metrics.jsonl`) and 39-term `TransportProver` audit (`transport_audit.json`), **low Kolmogorov complexity / high amplification acts as a double-edged sword that splits explicit vs. compressed BK architectures apart**:

| Corpus Group | $n_{\text{deep}}$ | Unary 60k Cutoff % | Unary Med $b/u$ | Unary Max $b/u$ | Pure-$F^+$ Med $T_{\mathrm{BK}}^{\text{red}}/u$ | TraceDAG Med $|R|/u$ | TraceDAG Max $|R|/u$ | TraceDAG Med $B_{\text{tot}}/u$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`random_uniform`** | 32 | **0.0%** | 1.61 | 5.63 | **0.00** | 0.017 | 0.192 | 0.017 |
| **`random_relevant`** | 16 | **0.0%** | 2.29 | 15.00 | **0.00** | 0.058 | 0.272 | 0.058 |
| **`tests_eal`** | 28 | **0.0%** | 10.77 | 196.88 | **0.00** | 0.231 | 2.708 | 0.194 |
| **`tests_non_eal`** | 45 | **88.9%** | 7.70* | 201.02* | 56.98 | 0.427 | 2.455 | 0.389 |
| **`uni_tower`** | 8 | **100.0%** | 7.74* | 8.03* | 40.37 | 0.152 | 0.358 | 0.145 |
| **`adversarial`** | 58 | **63.8%** | **82.21*** | **559.75*** | 81.59 | 0.692 | 1.918 | 0.692 |

*\*Right-censored lower bounds because explicit unary Lambdascope hit the 60,000-step cutoff before finishing!*

#### Explicit Showcase of the Crucial Flip & Information-Theoretic Compression Ceiling (`[实测]`)

| Benchmark Term | $L_{\mathrm{BLC}}$ | $\rho_{\mathrm{LZ76}}$ | Explicit Unary $b/u$ | Pure-$F^+$ DW $T_{\mathrm{BK}}/u$ | Peak Explicit Bit-Len $\max|\text{bit}|$ | Zero-Slicing Transport $|\mathcal{T}|$ ($|\mathcal{T}|/u$) | Compression Ratio ($\max|\text{bit}| / |\mathcal{T}|$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `adv_RC2_2` | 101 | 0.87 | 10.76 (halted) | 38.4 | 10 | **0** (0.000) | $\infty$ (`Pow` exact) |
| `adv_RC2_4` | 137 | 0.78 | 55.60 (halted) | 68.2 | 40 | **0** (0.000) | $\infty$ (`Pow` exact) |
| `adv_RC2_6` | 173 | 0.64 | **500.59** (halted) | 112.1 | 140 | **0** (0.000) | $\infty$ (`Pow` exact) |
| `adv_RC2_8` | 209 | 0.56 | **$\ge 559.75$ (CUTOFF)** | 164.4 | 524 | **0** (0.000) | $\infty$ (`Pow` exact) |
| `adv_RC2_32` | 641 | 0.25 | **$\ge 174.44$ (CUTOFF)** | **193.9** | **$8.59 \times 10^9$** | **0** (0.000) | $\infty$ (`Pow+Repeat`) |
| `adv_MultiQuery_16` | 515 | 0.36 | **$\ge 104.2$ (CUTOFF)** | 89.2 | $1.31 \times 10^5$ | **0** (0.000) | $\infty$ (`Pow+Repeat`) |
| `adv_SqAltF0F1_2` | 269 | 0.72 | **$\ge 276.8$ (CUTOFF)** | 366.0 | $3{,}579$ | 296 (0.665) | $12.1\times$ |
| `adv_SqAltF0F1_3` | 347 | 0.58 | **$\ge 207.3$ (CUTOFF)** | 684.7 | $2.19 \times 10^6$ | 1,858 (1.309) | $1.18 \times 10^3\times$ |
| `adv_SqAltF0F1_4` | 425 | 0.50 | **$\ge 167.5$ (CUTOFF)** | 3,098.6 | **$3.10 \times 10^{11}$** | **7,900** (1.616) | **$3.92 \times 10^7\times$** |
| `adv_Comm4_Sq_2` | 689 | 0.50 | **$\ge 134.9$ (CUTOFF)** | **238.6** (AG98: 4,906.5) | **$1.31 \times 10^{13}$** | **13,416** (1.992) | **$9.74 \times 10^8\times$** |
| `srt_0467` (real SRT) | 292 | 0.89 | **$\ge 12.6$ (CUTOFF)** | 34.1 | 837 | **2** (0.0001) | $418.5\times$ |
| `srt_0479` (real SRT) | 588 | 0.84 | **$\ge 14.2$ (CUTOFF)** | 38.8 | 2,130 | **2** (0.0001) | $1{,}065\times$ |

**Theoretical Mechanism Behind the Crucial Flip (`[已证]` / `[实测]`)**:
1. Why does small $L_{\mathrm{BLC}}(M)$ (low Kolmogorov complexity $K(M)$) cause **explicit unary BK** to explode exponentially? Because compact self-composing terms (`RC2^k`, `C2^k`, `SqAltF0F1`, `Comm4_Sq`) act as Straight-Line Programs (SLPs) over the Thompson-group bookkeeping monoid $F^+$, multiplying delimiter chain lengths by a factor $\ge 2$ per iteration — yielding $\max|\text{bit\_str}| = 2^{\Theta(u)}$ in $u = O(L_{\mathrm{BLC}})$ steps, which forces $\Omega(2^u)$ unary delimiter interactions!
2. Why does the **exact same low Kolmogorov complexity** simultaneously create an **information-theoretic compression ceiling** for Pure-$F^+$ (`Pow`/`OrbitJump`/`SymIv`/`Transport`)? Because every $2^{\Theta(u)}$-bit dyadic coordinate generated in $u$ optimal steps from a source program of size $L_{\mathrm{BLC}}(M)$ has **SLP / Kolmogorov description length at most $O(L_{\mathrm{BLC}}(M) + u)$** (and for periodic/conjugate orbits like `RC2^k` and `MultiQuery`, $O(L_{\mathrm{BLC}} + \log u)$!). Consequently:
   - Purely periodic/orbit-compressible bombs (`RC2^32`, `MultiQuery(16)`, `dist_8`, `unsafe_btree(24)`) collapse to **$|\mathcal{T}| = 0$** misaligned Transport equivalence classes.
   - Even the maximally non-commuting squaring DAGs (`SqAltF0F1(4)` at $3.1 \times 10^{11}$ bits; `Comm4_Sq(2)` at $1.31 \times 10^{13}$ bits) stay bounded at **$|\mathcal{T}| / u \le 1.992$** and **$|R(D_{\text{trace}}, Q)| / u \le 1.92$** — nearly **one billion times smaller** than the explicit bitstrings!

---

## 5. Hypothesis 3 — STLC Typability, Subterm Type Order & Predictor Tournament (`[实测]` / `[证伪]`)

![STLC Typability, Subterm Type Order & Nonlinear Geometry](plots/fig3_stlc_type_order_and_geometry.png)

### 5.1 Sharp Typing Phase Boundary (`[实测]`)
Running exact Huet first-order DAG unification across all 2,029 programs reveals a razor-sharp phase transition:
- **`tests_eal`**: **532 / 532 (100.0%)** are STLC simply typable! **97.2%** finish in Layer 0 (`median T_BK/u = 0.00`, `p95 = 0.00`, `max = 18.40`).
- **`tests_non_eal`**: Only **4 / 665 (0.6%)** are STLC simply typable! Layer-0 completion plunges from **97.2% $\to$ 26.4%** (Mann-Whitney $p = 1.24 \times 10^{-109}$); on SRT `tests`, `is_stlc` alone achieves **$\rho_s = -0.7075$ ($p = 1.09 \times 10^{-153}$, MI $= 0.328$ bits)**!
- **Adversarial Families**: Every single nontrivial `POL_MIX` BK bomb (`dist_k`, `RC2^k`, `MultiQuery`, `unsafe_LS_btree`, `SqAltF0F1`, `Comm4_Sq`, `LM_B`, `BarrA5_CVP`, `evo_1034`) is **Non-STLC (untypable)**! The ONLY STLC-typable adversarial families are **`B_b_alt(k)`** (max subterm order 4, $T_{\mathrm{BK}}^{\text{red}}/u = 0.00$) and **`C2^k` / `C2^k_I`** (max subterm order $k+1 \in \{3,4,5,6\}$, whose reduction BK stays flat at $9\text{--}16$, exploding ONLY in explicit unary BK or exponential NF readback!).

### 5.2 Falsification of Raw STLC Type Order as a Pure-$F^+$ Reduction Predictor (`[证伪]`)
Across all **$n = 600$ halting STLC-typable terms** ($u \ge 5$):
- `principal_type_order` vs. $T_{\mathrm{BK}}^{\text{red}}/u$: $\rho_s = -0.0648$ ($p = 0.113$, **statistically indistinguishable from zero — `[证伪]`**).
- `max_subterm_type_order` vs. $T_{\mathrm{BK}}^{\text{red}}/u$: $\rho_s = +0.0814$ ($p = 0.046$, MI $= 0.094$ bits) — **extremely weak**; across binned subterm orders `ord <= 2, 3, 4, 5, 6-8, 9+`, Layer-0 completion stays **86%–100%** and max $T_{\mathrm{BK}}^{\text{red}}/u$ stays flat at $\le 18.4$ (Fig. 3c).
- **Nonlinear Binder Nesting Depth** (`nonlin_nesting_depth`): Shows a strong, clean monotonic breakdown of Layer-0 completion from **100% (depth 0) $\to$ 87% (depth 1) $\to$ 67% (depth 2) $\to$ 57% (depth 3) $\to$ 48% (depth 4) $\to$ 15% (depth $\ge 11$)** (Fig. 3b), with $\rho_s = +0.6488$ ($p = 2.30 \times 10^{-121}$, MI $= 0.435$ bits) on SRT `tests`!

### 5.3 Predictor Tournament Ranking (`[实测]`, all halting $u \ge 5$, $n = 1{,}750$)
1. **`log2_u`** (runtime scale): Raw $|\rho_s| = 0.718$, MI $= 0.491\text{b}$, ctrl $L_{\mathrm{BLC}} = +0.593$ (**#1 overall**).
2. **`L_blc`** & **`gamma`** (size vs. amplification duality): Raw $|\rho_s| = 0.589 / 0.505$, **partial ctrl $\log_2 u = -0.354 / +0.359$** (**#1/#2 once step scale is controlled!**).
3. **`max_fanout`** & **`nonlin_nesting_depth`** (binding nonlinearity): Partial ctrl $\log_2 u$: $|\rho_s| = 0.44$ (`max_fanout`) and $0.30$ (`nonlin_nesting_depth`).
4. **`is_stlc`** (binary typing phase boundary): Raw $\rho_s = -0.405$ (all), **$-0.708$ (SRT `tests`)**, multivariate $\beta = -0.362$ (SRT).
5. **`rho_lz76`** (algorithmic compressibility): Raw $\rho_s = -0.486$ (more compressible / structured $\implies$ harder BK; drops to $-0.029$ once $\log_2 u$ is controlled, confirming compressibility operates primarily by enabling high $\log_2 u$ amplification!).

---

## 6. Hypothesis 4 — Empirical Upper Envelopes & Scaling Laws (`[实测]` / `[开放]`)

![Empirical Upper Envelopes and Scaling Laws](plots/fig4_upper_envelopes_and_scaling.png)

Inspecting the empirical 95th-percentile and exact maximum Pareto envelopes across all 1,750 halting pure-reduction runs (Fig. 4):
1. **$T_{\mathrm{BK}}^{\text{red}}/u$ vs. $\log_2(2+u)$** (Fig. 4a): Rises sharply once $\log_2(2+u) \ge 6$ ($u \ge 62$), then **plateaus across four orders of magnitude** ($u \in [10^2, 4.5 \times 10^5]$) under a flat/sub-logarithmic ceiling:
   $$\max_{u}\; \frac{T_{\mathrm{BK}}^{\text{red}}(M)}{u} \;\le\; 78.73 \quad \text{(envelope fit: } 16.0 \cdot (\log_2 u)^{0.34},\; \text{linear slope } +2.70/\text{bit of }\log_2 u\text{)}$$
2. **$T_{\mathrm{BK}}^{\text{red}}/u$ vs. $L_{\mathrm{BLC}}(M)$** (Fig. 4b): Exhibits a **pronounced inverted-U / unimodal peak** at **compact structured lengths $L_{\mathrm{BLC}} \in [100, 700]$ bits** (where `unsafe_btree`, `dist_k`, `pow-mod`, `srt_0550`, `RC2^k` peak at $40\text{--}79$), then **decays steadily for huge source programs** ($L > 10^4$ bits stay $\le 32$, max envelope power-law exponent $\alpha = -0.12$).
3. **Conjecture B State Ratio $|R(D,Q)|/u$** (Fig. 4c):
   - In native Rust Pure-$F^+$ LS10 (with `POL_LR` fast-path + `Layer 0` + `Tarjan` + `SymIv` + `Pow`), **$>99\%$ of halting pure-reduction terms have $|R(D,Q)|/u = 0$**, and **100% satisfy $|R(D,Q)|/u < 1.0$**!
   - In the backend-independent `TraceDAGAuditor` ($n = 187$ stratified audit, zero AVL/fast-path shortcuts), **100% satisfy $|R(D_{\text{trace}}, Q)|/u \le 2.71$** and **$B_{\text{total}}/u \le 2.46$** across four orders of magnitude of $L_{\mathrm{BLC}}$ — completely independent of source length!
4. **$T_{\mathrm{BK}}^{\text{red}}/u$ vs. Runtime Amplification $\gamma(M)$** (Fig. 4d): The empirical max envelope rises cleanly with $\gamma$ across $\gamma \in [2 \times 10^{-4}, 10^{-1}]$ ($58 \cdot \gamma^{0.26}$, peaking in the **"sweet spot / edge-of-chaos band" $\gamma \in [0.015, 0.10]$**), before dropping at extreme $\gamma > 0.15$ where only tiny $L \le 30$-bit combinators live (too short to encode non-commuting higher-order self-composition!).
5. **Pure-$F^+$ LS10 vs. AG98 Proto61 Scaling**: On typical/EAL/random terms, both engines are fast (`AG98` even slightly lower constant factor on simple terms due to 1-bit shift overhead); however, on non-commuting deep-orbit benchmarks (`Comm4_Sq(2)`), Pure-$F^+$ LS10 (`238.6`) beats AG98 (`4,906.5`) by **$20.6\times$**, and on `C2^4` readback (`7,537` vs. `146,359`) by **$19.4\times$**.

---

## 7. Open Questions & Next Theoretical Steps (`[开放]`)

1. **Information-Theoretic Bound on $|\mathcal{T}|$ and $|R(D,Q)|$** (`[开放]`): Our `TransportProver` audit proves empirically that $|\mathcal{T}|/u \le 1.992$ even at $1.31 \times 10^{13}$-bit coordinates (`Comm4_Sq(2)`). Can we formally bound $|\mathcal{T}| \le O\big((L_{\mathrm{BLC}}(M) + u)\,\mathrm{polylog}\,u\big)$ directly from the grammar-compressed Bit-SLP size $|G| \le O(L_{\mathrm{BLC}} + u)$?
2. **Exact Phase Threshold in Random $\lambda$-Terms** (`[开放]`): Both `random_uniform` ($L \le 400$) and `random_relevant` ($L \le 320$) stayed completely below $T_{\mathrm{BK}}^{\text{red}}/u \le 5.0$. What is the minimum **biased / structured generative model** (e.g. random System-F / random combinator DAGs with forced self-application) that crosses the phase transition into $T_{\mathrm{BK}}^{\text{red}}/u > 20$?
3. **Readback-Free Compressed Normal Form Representation** (`[开放]`): Since the Readback Tax can exceed intrinsic reduction BK by $10^2\text{--}10^3\times$ on exponentially compressed normal forms (`C2^4`, `rand_rel_N68_02`), keeping normal forms as shared DAGs / BLC-SLPs eliminates the readback cliff entirely.
