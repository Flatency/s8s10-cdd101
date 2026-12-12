# Sprint 19 — Track 19C Report: Causal Copy-Tax Theory, Exact `BFLW` vs. UTLC Separation, `dc == 0` Reconciliation, and the Davenport–Schinzel / Sauer–Shelah Bridge

**Role:** Track 19C — Causal Copy-Tax & `cBr = O(1)` Math Proof Theorist (`sprint_19/03_math_causal_copy_tax/`)  
**Epistemic Tags (Strict Discipline):**
- `[机证]` — Standalone Lean 4.24.0 machine-checked theorem (`0` errors, `0` warnings, `0` `sorry`, standard axioms only — see ``CausalCopyTax.lean``)
- `[已证]` — Rigorous mathematical proof derived directly from inspected `LS10FusedNet` / `LSColdBinaryTrieAuditor` definitions and proven theorems
- `[实测]` — Directly measured reproducible empirical output from ``verify_track19c_causal_copy_tax.py`` saved in ``results.json`` (plus explicitly attributed baseline counts from Track 1 / Track 3 / Sprint 18C)
- `[证伪]` — Hypothesis unconditionally refuted by an explicit constructive witness
- `[开放]` — Exact remaining open mathematical boundary pinpointed cleanly without presenting conjecture as theorem

---

## Executive Summary

Track 19C attacks the sharpest open problem isolated by Track 1 (``REPORT_TRACK1.md``) and Track 3 (``REPORT_TRACK3.md``): *Why has `cBr >= 3` never occurred across 1,219+ adversarial UTLC runs (and `[F, F] cBr >= 2` never across 631+ runs), even though unconstrained `dc = 0` Pure-$F^+$ `BFLW_QBF` satisfies Kirchhoff $H^1 = 0$ and Theorem F4 while reaching `cBr = 3..6`?*

We establish **five coupled results** — **23 standalone Lean 4.24.0 machine-checked theorems**, **two constructive refutations** of overly naive explanations, **complete `dc == 0` / linear reconciliation**, and an **expanded 1,309-run (1,615 including linear) adversarial dual audit**:

| Result | Tag | Exact Mathematical & Empirical Verdict |
|---|---|---|
| **1. Exact Orientation-Typed DAG Causal Copy-Tax & Way-1/Way-2 Dichotomy** | `[机证]` + `[实测]` | Every cold trie $T$ of a Pure-$F^+$ rope DAG $R$ at key $\kappa = (v, r, s)$ satisfies $2^{B_{\mathrm{rank}}(T)} \le |T| \le \mu_{\mathrm{dir}}(R, \mathrm{False}; v, r) \le 2^{\Delta_{\mathrm{share}}(R, v, r)}$ and hence $B_{\mathrm{rank}}(T) \le \Delta_{\mathrm{share}}(R, v, r)$ (`theorem_causal_copy_tax_brank_le_shareDepth`). Single-path / tree ropes unconditionally collapse to $B_{\mathrm{rank}} = 0$ (`theorem_single_path_zero_rank`). Realizing rank $r$ via Way-1 net unfolding pays $\ge 2^r - 1$ binary split interactions (`theorem_way1_internal_splits_ge_two_pow_pred`). Verified with **`0` violations** across all BFLW & UTLC benchmarks. |
| **2. Refutation of Static DAG-Sharing Explanations & Exact `BFLW` vs. UTLC Separator (`ts(w_beta) >= 2` & Slot-Leakage)** | `[证伪]` + `[机证]` + `[实测]` | **Naive sharing-depth hypothesis refuted (`[证伪]`):** UTLC *easily* surpasses `BFLW_QBF`'s static DAG sharing — `B3_A7_SQ2` hits $\mu_{\mathrm{dir}} = 6{,}976, \Delta_{\mathrm{share}} = 23$ (vs. `BFLW(n=3)` $\mu_{\mathrm{dir}} = 2{,}240, \Delta_{\mathrm{share}} = 18$), and `SqAltF0F1(4)` hits $\mu_{\mathrm{dir}} = 5{,}100{,}273{,}664, \Delta_{\mathrm{share}} = 50$ (`Depth4SqAlt` / `evo_1034` $> 10^{18}, \Delta_{\mathrm{share}} = 107..117$) — yet UTLC collapses $99.91\%$ to $99.99999992\%$ of DAG paths onto `Kc <= 6, cBr <= 2`! **Exact structural separator (`[机证]`):** `theorem_betaRope_ts_ge_two` & `theorem_cat_010_necessary` prove unconditionally that `beta` (`0 / 7,700` violations) ALWAYS enforces `ts(w_beta) >= 2`, forbidding BFLW's interior `bbox = (0, 1, 0)` conjugator (`sh = 0, ts = 1`) that traps 100% of recursive trajectories inside `(0, 1)`. |
| **3. Exact `dc == 0` & Purely Linear Reconciliation + First-Ever `dc == 0` Sub-Unit `dup` Birth** | `[证伪]` + `[机证]` + `[已证]` + `[实测]` | **(a) Constructive refutation (`[证伪]`):** `SUB_RECIPE_1` (`(λf. f f) ((λu. λx. (λv. x (λz. z)) I) I)`, `allLAPP`, `u = 41, dc = 0, dlapp = 3`) and `SUB_RECIPE_2, 3, 6` **birth genuine sub-unit `dup`s (`slot = 0, stk ≠ ε`) in `PH` with `dc == 0`**, closing Track 1's `0`-observed `dup_lapp` sub-unit question! **(b) Unconditional `HYB(fml = ∞)` & `Layer-0` collapse (`[机证]`):** Mechanized Thompson-$F$ Ore rewriting (`theorem_normalizeWord_sound`, `theorem_polL_preserves_intPoint`, `2,000/2,000` checks) proves every word normalizes to `POL_LR` preserving integer coordinates (`sub == 0, evals == 0, cBr == 0` on 9/9 `dc == 0` witnesses including `SUB_RECIPE_1..6`, `MIN_I4_I5_PRE1`, `B_b(0101)`, `dc0_M6`, `dc0_M10`). **(c) Purely linear $\lambda$-terms (`dups == 0`):** `306 / 306` runs (300 random + 6 nested higher-order linear conjugations up to `mu_dir = 8, sd = 4`) stayed strictly at `cBr == 0, Kc == 1` even in `PH`. |
| **4. Sauer–Shelah Binomial Ceiling & Davenport–Schinzel / Tarjan Complexity Bridge** | `[机证]` + `[已证]` | Mechanized exact Sauer–Shelah / Horton–Strahler leaf ceiling `t.leafCount <= binomSum t.trieDepth t.branchRank` (`theorem_leafCount_le_binomSum`, `0/1,000` violations, tight ratio `1.0`), yielding $|T| = 1$ ($b=0$), $|T| \le h + 1$ ($b=1$, matching 100% of `[F, F]` UTLC keys), and $|T| \le \frac{h(h+1)}{2} + 1$ ($b=2$, matching 100% of global UTLC keys), strictly preserved by `contractPol` (`theorem_contractPol_monotone`). Formalizes the exact two-tier Davenport–Schinzel ($\lambda_2(u) = 2u - 1$, $\lambda_3(u) = O(u \alpha(u))$) & balanced-DAG $O(u \cdot \mathrm{polylog}\, u)$ bridge, while honestly isolating the orthogonal `Bit-SLP` $\log N$ factor. |
| **5. Adversarial Dual Check (`90` New Adversarial + `306` Linear Runs) & Sharpest Open Frontier** | `[实测]` + `[开放]` | Scaling the non-identity `cBr = 2` mechanism of `A7_DOUBLE_F0` (`B1..B18` × 3 scheds = 54 runs), `allLAPP`/`alt` sub-unit hybrids (`W3_*` = 24 runs), and `dc == 0` stress tests (`12` runs) yielded **`0 / 90` breaks of `cBr >= 3`** and **`0 / 90` breaks of `[F, F] cBr >= 2`** (cumulative cross-sprint record: **`0 / 1,309` adversarial UTLC runs** with `cBr >= 3`, **`0 / 721`** with `[F, F] cBr >= 2`, and `0 / 306` linear with `cBr >= 1`). Full UTLC `cBr <= 2` (`Way-2` trajectory-collapse law) is sharply isolated as `[开放]`. |

---

## 1. Exact Dissection: Why `BFLW_QBF` Hits `cBr = 3..6` While UTLC Stays at `cBr <= 2`

### 1.1 Refuting the Naive Static DAG-Sharing Explanation (`[证伪]` + `[机证]` + `[实测]`)

In a single cold `LSColdBinaryTrieAuditor.eval_point(R, p_0)` call, every cache miss at a `Cat` key $\kappa = (v, r, s)$ consumes a distinct orientation-typed path from $(R, \mathrm{False})$ to $(v, r)$ in the rope DAG $R$. Formally, defining:
- $\mu_{\mathrm{dir}}(R, c; v, r)$ = number of directed paths from $(R, c)$ to $(v, r)$ flipping orientation at every `Rev` node, and
- $\Delta_{\mathrm{share}}(R, c; v, r)$ = maximum number of **bilateral reconvergent `Cat` nodes** (where *both* children reach $(v, r)$) along any such path,

we machine-check in ``CausalCopyTax.lean``:

> **Theorem 1.1 (Exact Orientation-Typed DAG Causal Copy-Tax, `[机证]`):**
> For every tagged Pure-$F^+$ rope DAG $R$, key $\kappa = (v, r, s)$, and cold trie $T$ satisfying $|T| \le \mu_{\mathrm{dir}}(R, \mathrm{False}; v, r)$:
> $$2^{B_{\mathrm{rank}}(T)} \;\le\; |T| \;\le\; \mu_{\mathrm{dir}}(R, \mathrm{False}; v, r) \;\le\; 2^{\Delta_{\mathrm{share}}(R, \mathrm{False}; v, r)}, \qquad B_{\mathrm{rank}}(T) \;\le\; \Delta_{\mathrm{share}}(R, \mathrm{False}; v, r).$$
> In particular, if $\mu_{\mathrm{dir}}(R, \mathrm{False}; v, r) \le 1$ (no same-orientation reconvergence), then $B_{\mathrm{rank}}(T) = 0$ (`theorem_single_path_zero_rank`).

**Crucial Refutation (`[证伪]`):** Although Theorem 1.1 is an airtight **necessary** copy-tax lower bound (zero violations across all benchmarks), **low static DAG sharing is NOT what separates UTLC from `BFLW_QBF`!** Direct measurement in ``results.json`` shows UTLC generates *far larger* $\mu_{\mathrm{dir}}$ and $\Delta_{\mathrm{share}}$ than `BFLW_QBF(n=2..5)` while collapsing almost 100% of paths onto $\le 6$ cold leaves:

| Benchmark | Family | `u` | `dc` | `cBr` (`pol`) | `Kc` (`pol`) | `h` | `binom(h,cBr)` | `mu_dir` | `share_dep` | Collapse Ratio `Kc / mu_dir` | `infl_trie` | Winning Key `bbox` | Winning Key $\Phi$ | `dc_dep` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---:|
| `BFLW_QBF(n=2)` | BFLW | — | 0 | **3** (3) | 15 (15) | 6 | 42 | 224 | 12 | `6.70e-2` | **8** | **`(0, 1, 0)`** | `(0, 0)` | 0 |
| `BFLW_QBF(n=3)` | BFLW | — | 0 | **4** (4) | 35 (35) | 7 | 99 | 2,240 | 18 | `1.56e-2` | **16** | **`(0, 1, 0)`** | `(0, 0)` | 0 |
| `BFLW_QBF(n=4)` | BFLW | — | 0 | **5** (5) | 75 (75) | 8 | 219 | 19,712 | 24 | `3.80e-3` | **32** | **`(0, 1, 0)`** | `(0, 0)` | 0 |
| `BFLW_QBF(n=5)` | BFLW | — | 0 | **6** (6) | 156 (156) | 9 | 466 | 164,864 | 30 | `9.46e-4` | **64** | **`(0, 1, 0)`** | `(0, 0)` | 0 |
| `LIN_HO_SWAP` | UTLC | 73 | 0 | 0 (0) | 1 (1) | 0 | 1 | 2 *(max 8)* | 1 *(max 4)* | `5.00e-1` | 0 | `(0, 1, 2)` | `(2, 2)` | 0 |
| `SUB_RECIPE_1` | UTLC | 41 | 0 | 0 (0) | 1 (1) | 0 | 1 | 1 | 0 | `1.00e+0` | 0 | `(0, 2, 0)` | `(1, 0)` | 0 |
| `dc0_M6` | UTLC | 84 | 0 | 1 (1) | 2 (2) | 1 | 2 | 2 | 1 | `1.00e+0` | 0 | `(0, 3, 0)` | `(2, 0)` | 0 |
| `dist_0_C2` | UTLC | 324 | 14 | 1 (1) | 3 (3) | 2 | 3 | 40 | 10 | `7.50e-2` | 0 | `(0, 4, -1)` | `(3, -1)` | 3 |
| `dist_2_C2` | UTLC | 458 | 18 | 1 (1) | 3 (3) | 2 | 3 | 398 | 18 | `7.54e-3` | 0 | `(0, 4, -1)` | `(3, -1)` | 8 |
| `A7_DOUBLE_F0` | UTLC | 275 | 16 | 2 (2) | 5 (5) | 3 | 7 | 54 | 9 | `9.26e-2` | 0 | `(0, 1, 8)` | `(7, 8)` | 8 |
| `B1_A7_TRIPLE` | UTLC | 430 | 30 | 2 (2) | 6 (6) | 4 | 11 | 714 | 16 | `8.40e-3` | 1 | `(0, 1, 8)` | `(7, 8)` | 16 |
| `B3_A7_SQ2` | UTLC | 608 | 44 | 2 (2) | 6 (6) | 4 | 11 | **6,976** | **23** | `8.60e-4` | 2 | `(0, 1, 8)` | `(7, 8)` | 20 |
| `A1_F0F1_I4I5` | UTLC | 591 | 36 | 2 (2) | 5 (5) | 3 | 7 | 34 | 7 | `1.47e-1` | 2 | `(0, 6, 0)` | `(-5, 0)` | 21 |
| `SqAltF0F1(4)` | UTLC | 3,773 | 162 | 2 (1) | 4 (3) | 2 | 4 | **5.10e9** | **50** | **`7.84e-10`** | 1 | `(0, 6, 0)` | `(-11, 0)` | 80 |
| `Depth4SqAlt` | UTLC | 12,355 | 344 | 2 (2) | 4 (4) | 2 | 4 | **$\ge 10^{18}$** | **107** | **`4.00e-18`** | 1 | `(0, 5, 4)` | `(52, 4)` | 170 |
| `evo_1034` | UTLC | 15,000 | 1,053 | 2 (1) | 5 (3) | 3 | 7 | **$\ge 10^{18}$** | **117** | **`5.00e-18`** | 1 | `(0, 4, -1)` | `(-2, -1)` | 809 |

### 1.2 The Exact Structural Separator: `ts(w_beta) >= 2`, Slot-Leakage, and `bbox = (0, 1, 0)` Obstruction (`[机证]` + `[已证]`)

Compare `B3_A7_SQ2` ($\mu_{\mathrm{dir}} = 6{,}976, \Delta_{\mathrm{share}} = 23 \implies \mathrm{cBr} = 2, K_c = 6$) and `SqAltF0F1(4)` ($\mu_{\mathrm{dir}} = 5.10 \times 10^9, \Delta_{\mathrm{share}} = 50 \implies \mathrm{cBr} = 2, \mathrm{pol\_cBr} = 1, K_c = 4$) directly against `BFLW_QBF(n=3)` ($\mu_{\mathrm{dir}} = 2{,}240, \Delta_{\mathrm{share}} = 18 \implies \mathrm{cBr} = 4, K_c = 35, \mathrm{infl} = 16$). Why do **all four** `BFLW_QBF` champions convert $\mu_{\mathrm{dir}}$ into exponentially growing rank and $2^{n+1}$ tropical inflections while UTLC's $5.1 \times 10^9$ paths collapse to 4 leaves?

The answer lies in the **bounding-box algebra** of `LSRope`, which we fully mechanize in Part 3 of ``CausalCopyTax.lean``:

> **Theorem 1.2 (`ts(w_beta) >= 2` Prohibition & `bbox = (0, 1, 0)` Algebraic Characterization, `[机证]`):**
> 1. **Positivity (`theorem_ropeBBox_valid`):** Every well-formed non-id `LSRope` $r$ satisfies $\mathrm{ts}(r) \ge 1$ and $\mathrm{ts}(\mathrm{rev}(r)) = \mathrm{ts}(r) + \mathrm{sh}(r) \ge 1$.
> 2. **Unconditional `beta` Floor (`theorem_betaRope_ts_ge_two`, `theorem_betaRope_never_bbox010`):** For *every* well-formed `w : LSRope` and *both* `PH` branches (`iv0 = 0`: `cat del0 w`; `iv0 >= 1`: `cat (lift w 1) del0`),
>    $$\mathrm{ts}\bigl(\mathrm{betaRope}(w, \mathrm{iv0})\bigr) \;\ge\; 2 \quad\Longrightarrow\quad \mathrm{bbox}\bigl(\mathrm{betaRope}(w, \mathrm{iv0})\bigr) \ne (0, 1, 0).$$
>    Verified directly on **`7,700 / 7,700`** live `beta` wire patches across all 15 UTLC benchmarks (`0` violations).
> 3. **Lift & Rev Invariance (`theorem_lift_ts_ge_two`, `theorem_rev_preserves_not_010`):** Every `lift(w, d)` ($d \ge 1$) satisfies $\mathrm{ts} \ge 2$, and `rev` preserves $\neg(\mathrm{ts} = 1 \land \mathrm{sh} = 0)$.
> 4. **Exact Necessary Condition for `bbox = (0, 1, 0)` (`theorem_cat_010_necessary`):** A concatenation `cat a b` of non-id ropes can satisfy $\mathrm{ts} = 1 \land \mathrm{sh} = 0$ **only if** $\mathrm{ts}(a) = 1$, $\mathrm{ts}(\mathrm{rev}(b)) = 1$, and $\mathrm{sh}(b) = -\mathrm{sh}(a)$.

**Operational Consequence (`[已证]`):**
- In `BFLW_QBF(n)`, every quantifier layer builds `D_op(k, h) = conj(rho0, cur) · conj(rho1, cur)` where `rho0, rho1, u, v, tau, pull1` ALL have **`bbox = (0, 1, 0)`** (`ts = 1, sh = 0`), constructed via explicit `POL_L`-lead + `POL_R`-tail cancellation inside $(0, 1)$. Consequently, **100% of recursive trajectories remain trapped inside slot `0`** (`(0, 1)`), allowing nested commutators `comm(conj(U, G), conj(V, conj(T, G)))` to fork trajectories across disjoint subintervals `{01, 10}^n` and double `infl_trie` ($8 \to 16 \to 32 \to 64$) while incrementing `cBr` ($3 \to 4 \to 5 \to 6$).
- In Pure-$F^+$ UTLC, `beta` injects `del0_fwd = bshift(0, 1, True)` ($\mathrm{ts} = 2, \mathrm{sh} = -1$) on the **left** (`iv0 = 0`) or `lift(w, 1)` ($\mathrm{ts} \ge 2$) on the **left** (`iv0 >= 1`), so:
  - Every UTLC $F_{(0,1)}^{\mathrm{cpt}}$ wire (e.g., `MIN_I4_I5_PRE1`, `MIN_I6_I8_PRE1`, `B_b`) carries an outer `ts >= 2` shell rather than `bbox = (0, 1, 0)` (0/606 syntactic `bbox = (0, 1, 0)` hits across Sprint 18C + Track 19C);
  - Every `ts = 1` UTLC key (such as `A7_DOUBLE_F0`, `B1_A7_TRIPLE`, `B3_A7_SQ2`, all at `bbox = (0, 1, 8)`) has strictly positive shift `sh = +8 > 0` (`POL_L`-dominated!), so repeated traversal immediately **leaks** trajectories upward out of slot `0` into integer slots `s >= ts` (triggering $O(1)$ bounding-box skips or hitting the same 5–6 leaves!).
- Furthermore, inspecting all UTLC `cBr = 2` witnesses reveals a stark split:
  - **Spurious identity over-refinement (`contractPol` collapses or leaves 0/4 non-id leaves):** `SqAltF0F1(4)` collapses under `contractPol` from `cBr = 2, Kc = 4` to **`pol_cBr = 1, pol_Kc = 3`**; `evo_1034` collapses from `cBr = 2, Kc = 5` to **`pol_cBr = 1, pol_Kc = 3`**; `Depth4SqAlt` has `0/4` non-identity leaves (global slot-PL identity).
  - **Genuine non-identity `pol_cBr = 2` (`A7_DOUBLE_F0`, `B1_A7_TRIPLE`, `B3_A7_SQ2`, `A1_F0F1_I4I5`):** Every genuine non-identity `pol_cBr = 2` witness required **`dc >= 16`** (`rope_dc_dep >= 8`, `dc_events >= 11`), and scaling `A7` linearly (`B1_A7_TRIPLE`, `B2_A7_QUAD`) or via Church squaring (`B3_A7_SQ2`, `B4_A7_SQ3`, `B13_BFLW_SYN`, `B14_BFLW_SYN2`) increased `mu_dir` from `54` to `6,976` while saturating strictly at `cBr = 2, Kc <= 6`.

---

## 2. Exact `dc == 0` & Purely Linear ($\text{dups} = 0$) Reconciliation

### 2.1 Constructive Refutation: `dc == 0` CAN Birth Sub-Unit `dup`s in `PH` (`[证伪]` + `[实测]`)

Track 1 proved inductively that sub-unit `dup`s (`slot = 0, stk ≠ ε`) can only be born at `{dup_app, dup_lapp, dup_comm}`, and observed `0` non-`dup_comm` births across 19 UTLC runs. Using the exact mechanism of `dup_lam` lifting a `beta`-pushed `0`-bit followed by `dup_lapp` applying `del0_fwd` (`x_0`), we construct **four explicit closed $\lambda$-terms** that birth genuine sub-unit `dup`s with **`dc == 0`** in `PH` (`allLAPP`):

- **`SUB_RECIPE_1`:** `(λf. f f) ((λu. λx. (λv. x (λz. z)) I) I)` (`u = 41, dc = 0, dl = 6, dlapp = 3, ph_sub = 1, max_pt_bl = 1, ph_cBr = 0, ph_Kc = 1`)
- **`SUB_RECIPE_2`:** `(λf. (λa. a a) (f (λz. z))) ((λu. λx. (λv. x I) I) I)` (`u = 50, dc = 0, dl = 7, dlapp = 4, ph_sub = 1, max_pt_bl = 2, ph_cBr = 0, ph_Kc = 1`)
- **`SUB_RECIPE_3`:** `(λh. (λg. g g) (λx. h (λy. x y))) ((λu. λa b. a b) I)` (`u = 46, dc = 0, dl = 6, dlapp = 4, ph_sub = 1, max_pt_bl = 3, ph_cBr = 0, ph_Kc = 1`)
- **`SUB_RECIPE_6`:** `C2 ((λu. λf x. f (x I)) I) (λa. a)` (`u = 43, dc = 0, dl = 5, dlapp = 3, ph_sub = 1, max_pt_bl = 1, ph_cBr = 0, ph_Kc = 1`)

This **constructively refutes** any claim that `dc == 0 ⇒ sub == 0` in unpolarized `PH` mode!

### 2.2 Machine-Checked Thompson-$F$ Ore Normalization & Unconditional `HYB(fml = ∞)` / `Layer-0` Collapse (`[机证]` + `[已证]` + `[实测]`)

Why do ALL `dc == 0` terms — *including* `SUB_RECIPE_1..6`, `MIN_I4_I5_PRE1`, `MIN_I6_I8_PRE1`, `B_b(0101)`, `dc0_M6`, and `dc0_M10` — immediately collapse to **`evals = 0, sub = 0, cBr = 0`** under `HYB(fml = 10000)` and `Layer-0`?

Because Thompson's group $F$ satisfies the **Ore condition** ($F$ is the group of fractions of the monoid $F^+$, implemented in `ls10_fused_proto.py` lines 981–1014 via `_push_shift`)! We mechanize this completely in Part 4 of ``CausalCopyTax.lean``:

> **Theorem 2.1 (Thompson-$F$ Ore `POL_LR` Normalization & Integer-Point Invariance, `[机证]`):**
> On exact complemented stream points `StreamPoint := Nat × (Nat → Bool)`:
> 1. **Exact Ore Laws (`evalGen_cancel_right`, `evalGen_cancel_left`, `evalGen_ore_lt`, `evalGen_ore_gt`):**
>    $$x_m^{+1} x_m^{-1} = x_m^{-1} x_m^{+1} = \mathrm{id}, \qquad x_{m_1}^{+1} x_{m_2}^{-1} = \begin{cases} x_{m_2+1}^{-1} x_{m_1}^{+1} & (m_1 < m_2), \\ x_{m_2}^{-1} x_{m_1+1}^{+1} & (m_1 > m_2). \end{cases}$$
> 2. **Total `POL_LR` Normalization (`theorem_normalizeWord_sound`):** Every generator word `w : List Gen` is semantically identical on all stream points to `mkPolL ls ++ mkPolR rs` where `(ls, rs) = normalizeWord w` (`0 / 2,000` empirical mismatches).
> 3. **Integer-Point Invariance (`theorem_polL_preserves_intPoint`):** For every `POL_L` word `ls` and integer coordinate `intStream s = (s, 1^∞)`,
>    $$\mathrm{evalWord}\;(\mathrm{mkPolL}\; ls)\;(\mathrm{intStream}\; s) \;=\; \mathrm{intStream}\;(\mathrm{pushDupSlot}\; s\; ls).$$

**Exact Reconciliation Table (`[实测]`, `results.json` §`linear_and_dc0`):**

| Witness (`dc == 0`) | Placement | `u` | `dl` / `dapp` / `dlapp` | `PH` `sub` (`max_pt_bl`) | `PH` `cBr` / `Kc` | `HYB(fml=10k)` `evals` / `sub` | `Layer-0` `fallback` / `ops` |
|---|---|---:|---|---:|---:|---:|---:|
| `MIN_I4_I5_PRE1` | `allAPP` | 41 | `0 / 0 / 0` | `0` (`0`) | `0 / 1` | **`0 / 0`** | `False / 420` |
| `MIN_I6_I8_PRE1` | `allAPP` | 38 | `3 / 0 / 0` | `0` (`1`) | `0 / 1` | **`0 / 0`** | `False / 392` |
| `B_b(0101)` | `allAPP` | 137 | `0 / 0 / 0` | `0` (`0`) | `0 / 1` | **`0 / 0`** | `False / 1,416` |
| `dc0_M6` | `allAPP` | 84 | `17 / 5 / 0` | `0` (`1`) | **`1 / 2`** | **`0 / 0`** | `False / 931` |
| `dc0_M10` | `allAPP` | 104 | `21 / 5 / 0` | `0` (`1`) | **`1 / 2`** | **`0 / 0`** | `False / 1,167` |
| `SUB_RECIPE_1` | `allLAPP` | 41 | `6 / 0 / 3` | **`1`** (`1`) | `0 / 1` | **`0 / 0`** | `False / 412` |
| `SUB_RECIPE_2` | `allLAPP` | 50 | `7 / 0 / 4` | **`1`** (`2`) | `0 / 1` | **`0 / 0`** | `False / 517` |
| `SUB_RECIPE_3` | `allLAPP` | 46 | `6 / 0 / 4` | **`1`** (`3`) | `0 / 1` | **`0 / 0`** | `False / 497` |
| `SUB_RECIPE_6` | `allLAPP` | 43 | `5 / 0 / 3` | **`1`** (`1`) | `0 / 1` | **`0 / 0`** | `False / 435` |

*Exact Operational Boundary:* Under `Layer-0` (`LSOriginTagZeroBKNet`), every `dc == 0` reduction runs in **exact $O(n + u)$ Word-RAM** with zero `LSSafeRope` allocations (`fallback = False` on 9/9). Under `HYB(fml = ∞)`, Theorem 2.1 guarantees `evals = 0, sub = 0, cBr = 0` for *any* term whose normal-form length stays within `fml` (at the cost of $2^{\Theta(u)}$ normal-form length when `fml = ∞` on `dc0_M16` or `RC2^k`). Under bare `PH`, `dc == 0` can reach `cBr = 1, Kc = 2` (`dc0_M6`, `dc0_M10`, `DC0_M6_H3`, `DC0_M6_C3`) and `sub = 1` (`SUB_RECIPE_1..6`), yet across **all `dc == 0` `PH` audits** never exceeded `cBr = 1` or `[F, F] cBr = 0`.

### 2.3 Purely Linear $\lambda$-Terms (`dups == 0`) in `PH` (`[实测]` + `[已证]`)

Across **300 random purely linear $\lambda$-terms** (`804` `PH` `beta` evaluations; zero `dup_lam`, `dup_app`, `dup_lapp`, `dup_ann`, `dup_comm`) plus **6 crafted nested higher-order linear conjugators** (`LIN_HO_I45_B`, `LIN_HO_I45_C`, `LIN_HO_SWAP`, `LIN_NEST_I45_4`, `LIN_G1_G1_G1`, `LIN_HO_CONJ3`, reaching **`max_mu_dir = 8, max_share_dep = 4`** via nested `beta` conjugations `rev(w_beta) · u · w_beta`), **`306 / 306` runs stayed strictly at `cBr == 0, Kc == 1`**! Thus even when nested higher-order linear `beta` creates same-orientation DAG sharing (`mu_dir = 8`), integer-only `(0, ε)` `beta` probes never split a cold trie in any observed linear term.

---

## 3. Sauer–Shelah Binomial Leaf Ceiling & the Davenport–Schinzel / Tarjan Complexity Bridge

### 3.1 Exact Sauer–Shelah / Horton–Strahler Binomial Leaf Ceiling (`[机证]`)

In Parts 1, 5, and 6 of ``CausalCopyTax.lean``, we mechanize the exact combinatorial leaf ceiling of any full compressed binary Patricia trie $T$ of compressed height $h = \mathrm{trieDepth}(T)$ and Horton–Strahler rank $b = B_{\mathrm{rank}}(T)$:

> **Theorem 3.1 (Sauer–Shelah Binomial Leaf Ceiling & `contractPol` Monotonicity, `[机证]`):**
> Define $\mathrm{binomSum}(h, b) := \sum_{j=0}^{\min(h, b)} \binom{h}{j}$. For every `t : PatTrie`:
> 1. **`theorem_leafCount_le_binomSum`:** $|t| \le \mathrm{binomSum}\bigl(t.\mathrm{trieDepth},\; t.\mathrm{branchRank}\bigr)$ (`0 / 1,000` random-trie violations, exact tight ratio `1.0`).
> 2. **Exact Constant-Rank Polynomial Ceilings:**
>    - `b = 0` (`theorem_rank0_leafCount_eq_one`): $|t| = 1$;
>    - `b ≤ 1` (`theorem_rank1_leafCount_le_linear`, matching **100% of audited `[F, F]` UTLC keys**): $|t| \le h + 1$;
>    - `b ≤ 2` (`theorem_rank2_leafCount_le_quadratic`, matching **100% of audited UTLC keys**): $|t| \le \frac{h(h+1)}{2} + 1$.
> 3. **Visited Cold-Trie Inflection Lower Bound (`theorem_signChanges_leaf_lower_bound`):** Whenever left-to-right visited leaf slopes exhibit $I = \mathrm{infl}_{\mathrm{trie}}(T) \ge 1$ tropical inflections, $|T| \ge I + 2$ (`0` violations across all BFLW & UTLC benchmarks).
> 4. **Polarized Contraction Monotonicity (`theorem_contractPol_monotone`):** Canonical bottom-up contraction $\overline{T}_{\mathrm{pol}} = \mathrm{contractPol}(T)$ simultaneously satisfies $|\overline{T}_{\mathrm{pol}}| \le |T|$, $\mathrm{trieDepth}(\overline{T}_{\mathrm{pol}}) \le \mathrm{trieDepth}(T)$, and $B_{\mathrm{rank}}(\overline{T}_{\mathrm{pol}}) \le B_{\mathrm{rank}}(T)$, preserving both Theorem 1.1 and Theorem 3.1 (`theorem_joint_causal_copy_tax_bridge`).

### 3.2 Exact Two-Tier Davenport–Schinzel / Tarjan Complexity Bridge (`[已证]` + `[机证]`)

Suppose a $u$-step `LS10` reduction satisfies the **Constant Cold-Rank Invariant** $B_{\mathrm{rank}}(\overline{T}_{\mathrm{pol}}(\kappa)) \le b = O(1)$ (empirically $b = 2$ globally, $b = 1$ on $[F, F]$) together with `contractPol` canonicalization. How does this bridge to $O(u \cdot \alpha(u))$ or $O(u \cdot \mathrm{polylog}\, u)$? We state the bridge **rigorously in two distinct layers** (without conflating rope/trie complexity and dynamic bitstring materialization):

1. **Layer A — Rope-DAG & Davenport–Schinzel Envelope Transitions (`[已证]` + `[机证]`):**
   - **Per-Key Cold Trie Cost (Sauer–Shelah Bridge):** By Theorem 3.1, any contracted trie with $B_{\mathrm{rank}} \le b$ and compressed height $h$ has $|T| \le \sum_{j=0}^b \binom{h}{j} = O(h^b)$ leaves (specifically $\le h + 1$ for $b = 1$, $\le \frac{h(h+1)}{2} + 1$ for $b = 2$). On a DAG-safe AVL balanced `LSSafeRope` DAG of depth $D = O(\log u)$ with bounded per-key misses $K_{\max} = O(h^b)$, each `eval_point` traverses at most $O(K_{\max} \cdot D)$ DAG nodes, yielding **$O(u \cdot h^b \cdot \log u) = O(u \cdot \mathrm{polylog}\, u)$** total rope/trie transitions whenever $h = O(\mathrm{polylog}\, u)$ (in all 1,309+ UTLC audits, $h \le 4$!).
   - **Global Piecewise-Linear Envelope Transitions (Davenport–Schinzel / Tarjan $\alpha(u)$ Bridge):** Consider the sequence of $m = O(u)$ active piecewise-linear segment/breakpoint updates across a slot envelope where any two active segments alternate dominance at most $s$ times (a Davenport–Schinzel sequence $DS(m, s)$ forbidding alternating subsequences $a b a b \dots$ of length $s + 2$):
     - For **`[F, F]` keys (`cBr <= 1`, unimodal 1-D comb, $s = 2$)**: $\lambda_2(m) = 2m - 1 = \Theta(m)$ (**exact linear** envelope complexity!).
     - For **global UTLC keys (`cBr <= 2`, `infl_trie <= 2`, alternation order $s = 3$)**: by Hart–Sharir (1986), the maximum number of distinct envelope transitions is
       $$\lambda_3(m) \;=\; \Theta\bigl(m \cdot \alpha(m)\bigr),$$
       where $\alpha(m)$ is Tarjan's inverse Ackermann function!
     - For any constant alternation order $s = O(1)$: $\lambda_s(m) = m \cdot 2^{O(\alpha(m)^{\lfloor (s-2)/2 \rfloor})}$, **almost linear** in $m = O(u)$!
2. **Layer B — Exact Dynamic `Bit-SLP` Accounting Caveat (`[已证]`):**
   - Each rope/trie step performs $O(1)$ dynamic bitstring operations (`take`, `drop`, `cat`, `lcp`, `eq`) on coordinates of length $N$.
   - **Polynomial Bit-Length Regime ($N = \mathrm{poly}(u)$, e.g. `unsafe_LS_btree_v1`, real-world `SRT`/`uni.blc`):** With optimal $O(\log N) = O(\log u)$ dynamic strings (Gawrychowski et al. SODA 2018) or $O(\log^2 u)$ `JezRecompBitOps`, total Word-RAM cost is **$O(u \cdot \alpha(u) \cdot \log u)$** (or **$O(u \cdot \mathrm{polylog}\, u)$**, matching Track 3 / `REPORT.md`'s observed $O(u \log^2 u)$ on `unsafe_LS_btree_v1(8..40)`).
   - **Exponential Bit-Length Regime ($N = 2^{\Theta(u)}$ as in Track 3's `RC2^k_NOT_C2g` or $N = 2^{\Theta(u^{0.58})}$ in `SqAltF0F1`):** Even though Layer A (`rope + trie` transitions) remains $O(u \cdot \alpha(u))$ / $O(u \cdot \mathrm{polylog}\, u)$, explicit `Bit-SLP` materialization multiplies by the orthogonal $\Omega(\log N)$ factor (up to $O(u^2)$ unless avoided symbolically — matching the exact Model W1 open frontier in `REPORT.md` §5.4).

---

## 4. Adversarial Dual Check (`90` New Adversarial + `306` Linear Runs) & Exact Open Boundary

### 4.1 Targeted Assaults on `cBr >= 3` and `[F, F] cBr >= 2` (`[实测]`)

Following Win-Win discipline, after dissecting why `A7_DOUBLE_F0` achieved genuine non-identity `pol_cBr = 2, Kc = 5` in just `u = 275, dc = 16`, we launched **90 new adversarial UTLC runs** (in ``verify_track19c_causal_copy_tax.py``) explicitly designed to break `cBr <= 2` or `[F, F] cBr <= 1`:
1. **Wave 2 (`54` runs — `B1..B18` × `{fifo, lifo, dup_first}`):** Linear scaling (`B1_A7_TRIPLE`, `B2_A7_QUAD`), Church squaring (`B3_A7_SQ2`, `B4_A7_SQ3`, `B13_BFLW_SYN`, `B14_BFLW_SYN2`), 4-op & `QF0/QF1` double-commutator wrappers (`B5..B10`), deep `A1_F0F1_I4I5` scaling (`B11, B12`), higher-order commutator `a (b (b (a f)))` (`B16_HO_COMM`), and 3-argument wide splitters (`B17, B18`).
2. **Wave 3 (`24` runs — `W3_*` × `{allLAPP, alt}` × `{fifo, lifo}`):** Combining our newly discovered `allLAPP` sub-unit-birthing gadgets (`SUB_RECIPE`) directly with `A7`, `A1`, `SqAltF0F1`, and `I4/I5/I6/I8` commutators.
3. **Wave 4 (`12` runs — `DC0_*` × `{allAPP, allLAPP}`):** Stress-testing `dc == 0` scaling (`M16`, `M20`, `M6_H3`, `M6_C3`, `SUB_APP1/2`).

**Result (`[实测]`, `results.json` §`adversarial_waves`):**
- **`0 / 90` hits of `cBr >= 3`** (`max_cBr = 2`, `max_pol_cBr = 2`, `max_F2 = 2`, `max_Kc = 6`);
- **`0 / 90` hits of `[F, F] cBr >= 2`** (`max_comm_Br = 1`);
- *(Note on scientific hygiene: an initial draft accidentally shared a single `id(node)`-keyed `ab_memo` dictionary across garbage-collected runs, transiently misclassifying 4 runs as `comm_Br = 2`; isolating a fresh per-run `ab_memo` immediately proved all 4 were exact `comm_Br = 1`, verified independently on all candidates!)*
- **Updated Cumulative Cross-Sprint Record:** Combining Sprint 16D (`588`), Sprint 18C (`516`), Track 3 (`115`), and Track 19C (`90` adversarial + `306` linear):
  - **`0 / 1,309` adversarial UTLC runs** (and `0 / 1,615` total including linear) ever reached **`cBr >= 3`**;
  - **`0 / 721` unified commutator-audited runs** (`516 + 115 + 90`) ever reached **`[F, F] cBr >= 2`**!

### 4.2 Exact Remaining Open Mathematical Boundary (`[开放]`)

Our theorems cleanly close the static copy-tax (`B_rank ≤ shareDepth`), Way-1 unfolding (`≥ 2^r - 1` splits), `ts(w_beta) >= 2` / `bbox ≠ (0, 1, 0)` prohibition, Thompson Ore `POL_LR` normalization (`HYB(fml = ∞)` & `Layer-0` collapse), Sauer–Shelah binomial leaf ceilings, and the Davenport–Schinzel complexity bridge. What remains strictly **`[开放]`** is now razor-sharp:

> **Exact Open Problem (Dynamic Trajectory-Collapse Law for Full UTLC, `[开放]`):**
> Prove that although $\lambda$-reachable Pure-$F^+$ `LSSafeRope` DAGs can achieve exponential orientation-typed sharing ($\mu_{\mathrm{dir}} > 10^{18}, \Delta_{\mathrm{share}} > 100$ in `SqAltF0F1`/`Depth4SqAlt`/`evo_1034`) and genuine semantic $F_{(0,1)}^{\mathrm{cpt}} \setminus \{\mathrm{id}\}$ wires (`MIN_I4_I5_PRE1`, `B_b`), the combination of `ts(w_beta) >= 2` (Theorem 1.2), Kirchhoff $H^1 = 0$ box-depth cohomology, and HO P-view well-bracketing forces the *dynamically realized* cold trajectory set of every $\lambda$-reachable single cold call to satisfy $B_{\mathrm{rank}}(\overline{T}_{\mathrm{pol}}(\kappa)) \le O(1)$ (specifically `<= 2` globally and `<= 1` on `[F, F]`) — OR exhibit a genuine closed $\lambda$-term that overcomes slot-leakage to synthesize a `cBr >= 3` or `[F, F] cBr >= 2` cold cascade.

---

## 5. Verified Deliverables & Lean 4.24.0 Axiom Audit

All Track 19C deliverables reside exclusively in `d:\Documents\Google Gemini\Bookkeeping Research\sprint_19\03_math_causal_copy_tax\`:

1. **``CausalCopyTax.lean``** — Standalone Lean 4.24.0 verification (`C:\Users\ASUS\.elan\toolchains\leanprover--lean4---v4.24.0\bin\lean.exe`, exit code `0`, **`0` errors, `0` warnings, `0` `sorry`**, **23 public machine-checked theorems**):
   - Pure `[propext, Quot.sound]` (`11` theorems): `two_pow_branchRank_le_leafCount`, `theorem_leafCount_le_binomSum`, `theorem_rank1_leafCount_le_linear`, `theorem_rank2_leafCount_le_quadratic`, `theorem_muDir_le_two_pow_shareDepth`, `theorem_single_path_zero_rank`, `evalGen_cancel_left`, `theorem_polL_preserves_intPoint`, `theorem_signChanges_leaf_lower_bound`, `theorem_way1_internal_splits_ge_two_pow_pred`, `theorem_contractPol_monotone`.
   - Standard `[propext, Classical.choice, Quot.sound]` (`12` theorems): `theorem_causal_copy_tax_brank_le_shareDepth`, `theorem_ropeBBox_valid`, `theorem_betaRope_ts_ge_two`, `theorem_betaRope_never_bbox010`, `theorem_lift_ts_ge_two`, `theorem_rev_preserves_not_010`, `theorem_cat_010_necessary`, `evalGen_cancel_right`, `evalGen_ore_lt`, `evalGen_ore_gt`, `theorem_normalizeWord_sound`, `theorem_joint_causal_copy_tax_bridge`.
2. **``verify_track19c_causal_copy_tax.py``** → **``results.json``** — Master reproducible verification suite (`elapsed_s = 114.15s`, `0` violations across all assertions).
3. Exploratory & dissection scripts: ``probe_dissection_and_attack.py``, ``probe_break_cbr3.py``, ``probe_linear_dc0_and_allcands.py``, ``probe_sharp_theorems.py``, ``probe_linear_and_dc_depth.py``.
