# Sprint 22 Track 22A (`Candidate 101` / `s8s10-cdd101`): $\Lambda_{\le 2}$ Single-Mark Litmus Test & Wave 4 Non-Invasive Lineage Tracer

**Date:** 2026-12-12  
**Project Codename:** `Candidate 101` (`s8s10-cdd101`)  
**Workspace Directory:** `sprint_22/01_lambda2_litmus_and_lineage/`  
**Epistemic Legend:** `[已证]` formally proved (Lean 4 / mathematical proof) · `[实测]` verified by exact lockstep execution · `[证伪]` refuted by constructive counterexample · `[开放]` open problem / unproven conjecture

---

## 1. Executive Summary & Binary-Switch Verdict

We implemented an exact lockstep simulator of `s8s10-bookkeeping`'s [`FrontCopyFanHistory`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/s8s10-bookkeeping/S8S10/FrontCopyFanHistory.lean) and [`ResidualRequests`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/s8s10-bookkeeping/S8S10/ResidualRequests.lean) (using balanced AVL Symbol-SLPs for exact arbitrary-length singleton-mark equality, LCP, LCS, and `Apart`) running alongside our exact Pure-$F^+$ `LS10FusedNet` oracle, and executed a full Wave 4 non-invasive lineage & `rev`-cancellation tracer across all 6 flagship families.

### The Binary-Switch Verdict (3-Part Precision Answer)

1. **`|Marks(d.owner)| == 1` in $\Lambda_{\le 2}$ — CONFIRMED 100% (`[已证]` in [`ForkProbe.lean`](file:///D:/Documents/ChatGPT/Bookkeeping%E7%A0%94%E7%A9%B6202612/ForkProbe.lean), `[实测]` here):**
   - Across **60 strict $\Lambda_{\le 2}$ litmus runs** (`83,014` fan nodes tracked, `24,803` collisions in Experiment 1) plus **348 placement/schedule matrix runs** and **280 `allLAPP` red-team runs**, **`max |Marks(d.owner)| == 1`** on 100.000% of reachable nodes.
   - **Important corpus boundary (`[实测]`):** Several flagship killers are **not** in $\Lambda_{\le 2}$: `dist_1..4` (`maxU = 5..8`, `|Marks|max = 4..7`), `SqAltF0F1(1..3)` (`maxU = 3`, `|Marks|max = 2`), `Comm4_Sq(1..2)` (`maxU = 4`, `|Marks|max = 3`), `unsafe_LS_btree(8..16)` (`maxU = 8..16`, `|Marks|max = 7..15`), and `M3_Bb68_SqAlt(1)` (`maxU = 3`, `|Marks|max = 2`). Meanwhile `C2 C2`, `RC2^3..16`, `RC2^k_NOT_C2g`, `L_C2^3..6`, `Salikhmetov`, `Omega`, `Y`, `SKI`, `MIN_I6_I8_PRE1`, `M1_Bb68_nested_C2`, `B2_C2_Bb_SUB`, and all 140 random closed $\Lambda_{\le 2}$ terms are strictly $\Lambda_{\le 2}$.

2. **General Placements (`allAPP` / `alt`) — BINARY SWITCH IS `NO` (`[证伪]` FOR BOTH `FrontCopyFanHistory` AND `ResidualRequests`!):**
   - **`FrontCopyFanHistory` is REFUTED (`[证伪]`) on `allAPP` even in pure $\Lambda_{\le 2}$ Church numerals!**
     - Across strict $\Lambda_{\le 2}$ runs in Experiment 1: **`5,128` False Negatives** (`fc_ast_err = 5,128`, `fc_mark_err = 5,128`, `FP = 0`, `FN = 5,128`; `6,303` overall across all 83 runs).
     - **Minimal $\Lambda_{\le 2}$ Counterexample #1:** `RC2^3 = C2 (C2 C2)` (`allAPP`, every schedule `fifo/lifo/dup_first/hybrid`, 48 steps, size 22). At **step 36**, `dupPos(81)` (`fc_word = []`) meets `dupNeg(85)` (`fc_word = [afbbf, aabbf]`). Ground truth is **`ANN`**, yet `FrontCopyFanHistory` predicts **`COMM`**. Driving the actual net with `FrontCopyFanHistory.compareRequests` causes **infinite non-terminating fan explosion** (`255` nodes at `u=500`, `1,136` nodes on `RC2^4` at `u=1000`, `3,371` nodes on `L_C2^4` at `u=2000`), whereas Pure-$F^+$ `LS10` halts cleanly (`u=48, 83, 171`).
     - **Minimal $\Lambda_{\le 2}$ Counterexample #2 (`Apart`-on-`ANN`!):** `L_C2^4 = ((C2 C2) C2) C2` (`allAPP`, **step 84**). `dupPos(125)` has `fc_word = [fffbbf, ffabbaf, fffbbaf, ffabbf]` and `dupNeg(180)` has `fc_word = [fffbbf, ffabbaf, fffbbaf, ffabbaf, fabbf, abbaf, fffbbaf, ffabbf]`. They disagree at position `-3` from the right (`ffabbaf != abbaf`), so **`Apart(125, 180) == True`**, **YET the true interaction is `ANN`** (`21` such `Apart`-on-`ANN` collisions in strict $\Lambda_{\le 2}$ `L_C2^4..6`)! Hence **no** prefix/suffix/`Apart` predicate on `FrontCopyFanHistory` singleton words can recover `ANN`/`COMM` on `allAPP`.
     - **Exact Root Cause (`[实测]`):** **Asymmetric front-copying** in `FrontCopyFanHistory.born` (`dupPos` stays unmodified as `outer.asFront`, while `dupNeg` gets wrapped by `copied(outer, inner, side)`) interacting with **`dupPos >< app` polarity inversion** (the **unique** 10-tag interaction rule that flips a `dupPos` front into a `dupNeg` front!), coupled with Pure-$F^+$ bidirectional **`rev` cancellation** erasing the crossing outer fan's shift when the twin fronts reconverge.
   - **`ResidualRequests` (frozen fronts) is REFUTED (`[证伪]`) in the opposite direction (`FP > 0`) on `allAPP` and `alt`:**
     - `81` False Positives on `Salikhmetov = D (λx. D (λy. y x))` (`allAPP`, step 13; causes spurious 17-step halt, formally proved in [`SpuriousGroupedHalt.lean`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/s8s10-bookkeeping/S8S10/SpuriousGroupedHalt.lean)).
     - **`1` False Positive on normalizing $\Lambda_{\le 2}$ `RC2^4` under `alt` (step 79!)** (`p_fc = [fbbf, afbbaf, aafbbf, afbbaf]`, `n_fc = [fbbaf, afbbaf, aafbbf, afbbaf]`, frozen by `RR` to identical `[afbbaf, aafbbf, afbbaf]`, `w_ab = ID`, true = `COMM`).

3. **Pure Lazy `allLAPP` Placement (`allLAPP` + `nfrc`) — SHARP PHASE SPLIT (`[实测]` `0` ERRORS ACROSS `> 30,000` COLLISIONS, `[开放]` FORMALLY):**
   - Across **every single `allLAPP` run tested** (`exp1` + `exp1b` + `exp1c` + heavy killer stress test: `300+` runs, `> 30,000` collisions across `C2 C2`, `RC2^3..6`, `L_C2^3..5`, `Salikhmetov`, `M1_Bb68`, `B2_C2_Bb_SUB`, `SqAltF0F1(1..2)`, `Comm4_Sq(1)`, `dist_1..4`, `unsafe_LS_btree(8)`, `EVO_1034`, `FUZZ_CE`, `Y`, `SKI`, 20 targeted attacks, and 140 random closed $\Lambda_{\le 2}$ terms across `fifo`, `lifo`, `dup_first`, `hybrid`, and `nfrc_first`):
     - **`dupPos >< app` NEVER FIRED (`dup_app == 0` on 100.000% of runs)!**
     - **`FrontCopyFanHistory` errors = `0` (`FP = 0, FN = 0, Apart-on-ANN = 0`)!**
     - **`ResidualRequests` errors = `0` (`FP = 0, FN = 0`)!**
     - **Pure-$F^+$ `rev_cancel_involved` = `0` and `Cat` diamond splits = `0..1`!**
   - **Structural Mechanism (`[开放]` candidate theorem):** Under `allLAPP` + `nfrc`, every `dupPos(k)` born at `lam >< dupNeg(k)` is enclosed inside the box of its matching `dupNeg(k)` on `lam.2`, and every application inside is a lazy `lapp`. A consumer cannot rotate an inner `lapp -> app` until `dupNeg(k)` has swept across it, placing a matching `dupNeg(k)` shield in front of `app.0`; thus `dupPos(k)` annihilates before it can ever hit `app.0`. Without `dupPos >< app`, no `dupPos` ever flips back into a `dupNeg` front — eliminating the asymmetric front-copy bug **at the price of `10×–60×` more `u` commits** due to lazy unsharing!

---

## 2. Experiment 1: $\Lambda_{\le 2}$ Single-Mark Litmus Test Results (`[实测]`)

Script: [`exp1_lambda2_litmus.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1_lambda2_litmus.py) · Data: [`exp1_litmus_results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1_litmus_results.json)

### 2.1 Main Litmus Table (Selected Killers + Aggregate over 40 Random $\Lambda_{\le 2}$ Terms)

| Benchmark | $\Lambda_{\le 2}$ | `maxU` | Placement / Sched | `u` | Collisions (`ANN`/`COMM`) | `max \|Marks\|` | `fcAST` err | `fcMRK` err | `rrMRK` err | `Apart` on `ANN` |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `C2 C2` | **Y** | 2 | `allAPP` / `fifo,lifo,df` | 25 | 4 (3/1) | **1** | 0 | 0 | 0 | 0 |
| `C2 C2` | **Y** | 2 | `allLAPP` / `fifo` | 47 | 8 (6/2) | **1** | 0 | 0 | 0 | 0 |
| `RC2^3` | **Y** | 2 | `allAPP` / `fifo` | 48 | 11 (6/5) | **1** | **2** (FN) | **2** (FN) | 0 | 0 |
| `RC2^4` | **Y** | 2 | `allAPP` / `fifo` | 83 | 24 (13/11) | **1** | **6** (FN) | **6** (FN) | 0 | 0 |
| `RC2^8` | **Y** | 2 | `allAPP` / `fifo` | 847 | 388 (141/247) | **1** | **126** (FN) | **126** (FN) | 0 | 0 |
| `RC2^12` | **Y** | 2 | `allAPP` / `fifo` | 10,000 | 6,152 (2,069/4,083) | **1** | **2,046** (FN) | **2,046** (FN) | 0 | 0 |
| `RC2^16` | **Y** | 2 | `allAPP` / `fifo` | 9,984 | 8,655 (2,896/5,759) | **1** | **2,871** (FN) | **2,871** (FN) | 0 | 0 |
| `RC2^4..16_NOT_C2g` | **Y** | 2 | `allAPP` / `fifo` | 108..264 | 25..61 | **1** | 0 | 0 | 0 | 0 |
| `L_C2^4` | **Y** | 2 | `allAPP` / `fifo` | 171 | 64 (33/31) | **1** | **18** (FN) | **18** (FN) | 0 | **2** |
| `L_C2^5` | **Y** | 2 | `allAPP` / `lifo` | 5,504 | 4,741 (59/4,682) | **1** | **27** (FN) | **27** (FN) | 0 | **10** |
| `L_C2^6` | **Y** | 2 | `allAPP` / `lifo` | 5,248 | 4,339 (433/3,906) | **1** | **26** (FN) | **26** (FN) | 0 | **9** |
| `MIN_I6_I8_PRE1` | **Y** | 2 | `allAPP` / `fifo,lifo` | 38 | 2 (2/0) | **1** | 0 | 0 | 0 | 0 |
| `M1_Bb68_nested_C2` | **Y** | 2 | `allAPP` / `fifo,lifo` | 108 | 30 (23/7) | **1** | **4** (FN) | **4** (FN) | 0 | 0 |
| `Salikhmetov` | **Y** | 2 | `allAPP` / `fifo` | 500 | 247 | **1** | 0 | 0 | **81** (FP) | 0 |
| `dist_1..4` | N | 5..8 | `allAPP` / `fifo` | 350..551 | 89..149 | 4..7 | 0 | 0 | 0 | 0 |
| `dist_1..4` | N | 5..8 | `allLAPP` / `fifo` | 10,000 | 2,800..2,972 | 4..7 | 0 | 0 | 0 | 0 |
| `SqAltF0F1(1..3)` | N | 3 | `allAPP` / `fifo` | 143..1,408 | 39..433 | 2 | **12..92** | **12..92** | 0 | **2..22** |
| `Comm4_Sq(1..2)` | N | 4 | `allAPP` / `fifo` | 561..4,480 | 153..1,399 | 3 | **34..327** | **34..327** | 0 | **6..39** |
| `unsafe_LS_btree(8..16)` | N | 8..16 | `allAPP` / `fifo` | 485..1,485 | 179..499 | 7..15 | **58..122** | **58..122** | 0 | **14..30** |
| `M3_Bb68_SqAlt(1)` | N | 3 | `allAPP` / `fifo,lifo` | 178 | 41 (32/9) | 2 | **12** | **12** | 0 | **2** |
| **40 random closed $\Lambda_{\le 2}$** | **Y** | 2 | `allAPP`/`allLAPP` | 14..384 | 0..156 | **1** | 0 | 0 | 0 | 0 |
| **Strict $\Lambda_{\le 2}$ Total (60 runs)** | **Y** | **2** | mixed | — | **24,803** | **1** | **5,128** | **5,128** | **0**\* | **21** |

*\*Note: `Salikhmetov` was added in Experiment 1B / Dissection, where `ResidualRequests` immediately incurs `81` False Positives (`allAPP`) and `RC2^4` incurs `1` False Positive (`alt`). Notice also that `fcAST` errors == `fcMRK` errors identically (`5,128 == 5,128` and `6,303 == 6,303`): associative re-parenthesization of `History` ASTs was never the cause of mismatch.*

### 2.2 Dissection of the Minimal Counterexamples (`[实测]`, [`dissect_lambda2_counterexamples.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/dissect_lambda2_counterexamples.py))

1. **Counterexample 1 (`FrontCopyFanHistory` False Negative & Non-Termination on `RC2^3 = C2 (C2 C2)`, `allAPP`, step 36):**
   - Step 15 (`dup_comm(24, 30)`): spawns twin `dupPos` fronts `51` and `52` (both `orig_id = 2`, `fc_word = []`).
   - Step 16 (`dup_lam(34, 29)`): spawns twin fronts `55: dupPos([afbbf])` and `56: dupNeg([afbbf])` (both `orig_id = 12`).
   - Step 23 (`dup_app(51, 38)`): `51` produces `70: dupPos([])` (stays positive).
   - **Step 24 (`dup_app(52, 42)`): `52` produces `73: dupNeg([])` — POLARITY FLIPPED AT `dupPos >< app`!**
   - Step 29 (`dup_comm(70, 56)`): `70` is `dupPos` (`outer`), so child `81: dupPos` keeps **`fc_word = []`**.
   - Step 32 (`dup_comm(55, 73)`): `73` is `dupNeg` (`inner`), so child `85: dupNeg` is wrapped to **`fc_word = [afbbf, aabbf]`**.
   - **Step 36 (`81 >< 85`):** True interaction is **`ANN`** (and `w_ab` carries a Pure-$F^+$ `rev` cancellation of `55/56`'s shift). `FrontCopyFanHistory` sees `[] != [afbbf, aabbf]` → predicts **`COMM`** → triggers infinite self-duplication (`255` nodes at `u=500`, never halts!).

2. **Counterexample 2 (`FrontCopyFanHistory` `Apart`-on-`ANN` on `L_C2^4 = ((C2 C2) C2) C2`, `allAPP`, step 84):**
   - `pos_id = 125` (`fc_word = [fffbbf, ffabbaf, fffbbaf, ffabbf]`) meets `neg_id = 180` (`fc_word = [fffbbf, ffabbaf, fffbbaf, ffabbaf, fabbf, abbaf, fffbbaf, ffabbf]`).
   - `lcs = 2 < min(4, 8)`, so **`Apart(125, 180) == True`** (`ffabbaf != abbaf` at index `-3` from right), **yet ground truth is `ANN`**. `ResidualRequests` keeps both as `[fffbbaf, ffabbf]` (`rr_mark_eq = True`), confirming the spurious divergence came entirely from asymmetric front-copying after `dup_app`.

3. **Counterexample 3 (`ResidualRequests` False Positives on `Salikhmetov` `allAPP` step 13 & `RC2^4` `alt` step 79):**
   - On `Salikhmetov` (`allAPP`, step 13): `30: dupPos([fbf])` meets `25: dupNeg([fba])`; both are fronts of `orig_id = 4` (`fc_apart = True`, `w_ab = ID`, true = `COMM`), yet `RR` freezes both to `[] == []` → False Positive.
   - On normalizing `RC2^4` (`alt`, step 79): `198: dupPos([fbbf, afbbaf, aafbbf, afbbaf])` meets `144: dupNeg([fbbaf, afbbaf, aafbbf, afbbaf])` (`w_ab = ID`, `a_iv = (1, 4)`, `b_iv = (0, 2)`, true = `COMM`), yet `RR` freezes both to `[afbbaf, aafbbf, afbbaf]` → False Positive.

### 2.3 Placement $\times$ Schedule Phase-Split Matrix (`[实测]`, [`exp1b_placement_schedule_matrix.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1b_placement_schedule_matrix.py) & [`exp1c_alllapp_redteam.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1c_alllapp_redteam.py))

| Placement Regime | Runs Audited | Collisions | `dupPos >< app` | `FrontCopyFanHistory` Err (FP / FN / `apANN`) | `ResidualRequests` Err (FP / FN) |
|---|---:|---:|---:|---:|---:|
| `allAPP` (named $\Lambda_{\le 2}$ $\times$ 4 scheds) | 36 | 2,081 | $>0$ | **128** (0 / **128** / **8**) | **324** (**324** / 0) |
| `alt` (named $\Lambda_{\le 2}$ $\times$ 4 scheds) | 36 | 3,225 | 0 | **0** (0 / 0 / 0) | **4** (**4** / 0) |
| `allLAPP` (named $\Lambda_{\le 2}$ $\times$ 4 scheds) | 36 | 12,457 | **0** | **0** (0 / 0 / 0) | **0** (0 / 0) |
| `allLAPP` (20 targeted attacks $\times$ 4 scheds + 100 rand $\times$ 2) | 280 | 6,356 | **0** | **0** (0 / 0 / 0) | **0** (0 / 0) |
| `allLAPP` (heavy killers: `RC2^6`, `L_C2^5`, `SqAlt(2)`, `Comm4(1)`, `unsafe_bt(8)`, `EVO_1034`, `FUZZ_CE`) | 7 | 8,628 | **0** | **0** (0 / 0 / 0) | **0** (0 / 0) |

---

## 3. Experiment 2: Full Wave 4 Non-Invasive Lineage Tracer (`[实测]`)

Script: [`exp2_wave4_lineage_tracer.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp2_wave4_lineage_tracer.py) · Data: [`exp2_wave4_lineage_results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp2_wave4_lineage_results.json)

Every reconvergence / diamond query across all 6 flagship families is classified at **Level A (Physical Fan Collisions)** and **Level B (Pure-$F^+$ Internal `Cat` Trie Diamond Splits)** into:
- **Type 1 (`permanent_split`):** distinct lexical origin / `Apart` (`Front.split_forever`) / single-cut non-rev leaf split;
- **Type 2 (`transport_resolved`):** exact match or synchronized `Transport(L, A, B, R)` / prefix-suffix shift / unary comb (`cBr == 1`);
- **Type 3 (`independent_re_diff`):** unexplained split / bilateral independent re-differentiation (`cBr >= 2`, with `independent_mask_depth = F2_bound`);
- **`rev_cancel_involved`:** active bidirectional `rev` inverse cancellation (`min(|p1|, |pop2|) > 0` across a `rev` subtree, or `LSSafeRopeOps` mirror/shift cancellation).

### 3.1 Master Wave 4 Classification Table Across All 6 Flagship Families

| Flagship Run | Placement | `u` | Fan Col (`T1` / `T2` / `T3`) | Fan `rev_cancel` | `Cat` Splits (`cT1` / `cT2` / `cT3`) | `max cBr` | `indep_mask_depth` | `Cat` `rev_cancel` Splits |
|---|---|---:|---|---:|---|---:|---:|---:|
| `RC2^2_NOT_C2g` | `allAPP` | 82 | 19 (4 / 15 / **0**) | 3 | 36 (21 / 15 / **0**) | 1 | 0 | 7 (19.4%) |
| `RC2^4_NOT_C2g` | `allAPP` | 108 | 25 (4 / 21 / **0**) | 9 | 63 (40 / 23 / **0**) | 1 | 0 | 15 (23.8%) |
| `RC2^8_NOT_C2g` | `allAPP` | 160 | 37 (4 / 33 / **0**) | 21 | 106 (75 / 31 / **0**) | 1 | 0 | 23 (21.7%) |
| `RC2^12_NOT_C2g` | `allAPP` | 212 | 49 (4 / 45 / **0**) | 33 | 143 (97 / 46 / **0**) | 1 | 0 | 30 (21.0%) |
| `RC2^16_NOT_C2g` | `allAPP` | 264 | 61 (4 / 57 / **0**) | 45 | 173 (125 / 48 / **0**) | 1 | 0 | 38 (22.0%) |
| `RC2^8_NOT_C2g` | `allLAPP` | 10,000 | 2,621 (381 / 2,240 / **0**) | **0** | 1 (1 / 0 / **0**) | 1 | 0 | **0** (0.0%) |
| `SqAltF0F1(1)` | `allAPP` | 143 | 39 (9 / 30 / **0**) | 5 | 63 (54 / 9 / **0**) | 1 | 0 | 5 (7.9%) |
| `SqAltF0F1(2)` | `allAPP` | 445 | 136 (31 / 105 / **0**) | 32 | 590 (123 / 467 / **0**) | 1 | 0 | 326 (55.3%) |
| `SqAltF0F1(3)` | `allAPP` | 1,408 | 433 (81 / 352 / **0**) | 126 | 3,947 (333 / 3,362 / **252**) | **2** | **2** | 2,801 (71.0%) |
| `SqAltF0F1(4)` | `allAPP` | 3,328 | 1,029 (156 / 873 / **0**) | 365 | 9,721 (720 / 8,950 / **51**) | **2** | **2** | 6,687 (68.8%) |
| `SqAltF0F1(2)` | `allLAPP` | 6,000 | 1,878 (255 / 1,623 / **0**) | **0** | 1 (1 / 0 / **0**) | 1 | 0 | **0** (0.0%) |
| `Comm4_Sq(1)` | `allAPP` | 561 | 153 (26 / 127 / **0**) | 36 | 673 (178 / 495 / **0**) | 1 | 0 | 359 (53.3%) |
| `Comm4_Sq(2)` | `allAPP` | 3,968 | 1,260 (213 / 1,047 / **0**) | 424 | 6,416 (1,068 / 5,348 / **0**) | 1 | 0 | 4,394 (68.5%) |
| `Comm4_Sq(1)` | `allLAPP` | 6,000 | 1,997 (294 / 1,703 / **0**) | **0** | **0** (0 / 0 / **0**) | 0 | 0 | **0** (0.0%) |
| `L_C2^4_fifo` | `allAPP` | 171 | 64 (31 / 33 / **0**) | 20 | 10 (9 / 1 / **0**) | 1 | 0 | 1 (10.0%) |
| `L_C2^5_lifo` | `allAPP` | 5,504 | 4,741 (4,682 / 59 / **0**) | 42 | 26 (13 / 13 / **0**) | 1 | 0 | 13 (50.0%) |
| `L_C2^6_lifo` | `allAPP` | 6,000 | 4,965 (4,469 / 496 / **0**) | 41 | 48 (27 / 21 / **0**) | 1 | 0 | 21 (43.8%) |
| `L_C2^5` | `allLAPP` | 1,792 | 687 (194 / 493 / **0**) | **0** | **0** (0 / 0 / **0**) | 0 | 0 | **0** (0.0%) |
| `Tuple-DISJ_1..4` (disj/hit) | `allAPP` | 47..125 | 1..3 (0..1 / 1..2 / **0**) | **0** | 11..71 (6..46 / 5..25 / **0**) | 1 | 0 | 3..25 |
| `Tuple-DISJ_1..3` (84 exh.) | `allAPP` | — | 174 (45 / 129 / **0**) | **0** | 2,057 (1,341 / 716 / **0**) | 1 | 0 | — |
| **`BFLW_QBF(n=2)`** | `alg_F+` | 17 probes | — | — | 3,609 (26 / 405 / **3,178**) | **4** | **7** | **3,246** (89.9%) |
| **`BFLW_QBF(n=3)`** | `alg_F+` | 33 probes | — | — | 10,739 (19 / 508 / **10,212**) | **5** | **8** | **10,283** (95.8%) |
| **`BFLW_QBF(n=4)`** | `alg_F+` | 65 probes | — | — | 30,219 (17 / 556 / **29,646**) | **6** | **9** | **29,703** (98.3%) |
| **`BFLW_QBF(n=5)`** | `alg_F+` | 65 probes | — | — | 59,393 (17 / 628 / **58,748**) | **7** | **10** | **58,877** (99.1%) |

### 3.2 Key Structural Takeaways from Wave 4 (`[实测]`)

1. **Zero Unexplained Fan Splits Across All 5 $\lambda$-Calculus Flagship Families (`Fan T3 == 0`):** Every single physical fan collision across `RC2^k_NOT_C2g`, `SqAltF0F1(1..4)`, `Comm4_Sq(1..2)`, `L_C2^4..6`, and `Tuple-DISJ_1..4` (exhaustive 84 pairs + `k=4`) falls strictly into Type 1 (`permanent_split`) or Type 2 (`transport_resolved`).
2. **Stark Chasm Between $\lambda$-Calculus Flagships and `BFLW_QBF(2..5)`:**
   - In all 5 $\lambda$-calculus flagship families, `Cat` trie `cBr` is capped at **`<= 2`** (`iMD <= 2`), with Type 3 (`independent_re_diff`) equal to **0%** on 4 of the 5 families and at most **0.5%–6.4%** on `SqAltF0F1(3..4)`.
   - In `BFLW_QBF(n=2..5)`, Type 3 (`independent_re_diff`) explodes exponentially from **88.1% to 98.9%** of all diamond splits (`3,178 -> 58,748`), with `max_cBr = n + 2` (`4, 5, 6, 7`) and `independent_mask_depth = n + 5` (`7, 8, 9, 10`), driven **89.9%–99.1%** by bidirectional `rev` inverse cancellation (`cRevC`).
3. **Why Bidirectional `rev` Cancellation Matters in Eager `allAPP` vs Lazy `allLAPP`:**
   - Under `allAPP`, `SqAltF0F1(3..4)` and `Comm4_Sq(2)` exhibit **68.5%–71.0%** `rev`-cancellation involvement on `Cat` diamond splits (and **33.7%–35.5%** on fan collisions), which is **also** the exact mechanism that causes `FrontCopyFanHistory` (an append-only history monoid with no inverse!) to desynchronize once `dupPos >< app` flips front polarity.
   - Under `allLAPP`, `rev_cancel_involved` drops identically to **0** (`CatSp <= 1`) on `RC2^8_NOT_C2g`, `SqAltF0F1(2)`, `Comm4_Sq(1)`, and `L_C2^5` — explaining why append-only `FrontCopyFanHistory` achieves **0 errors** under `allLAPP`, while paying a massive lazy-unsharing `u`-step penalty (`u = 10,000` vs `160` on `RC2^8_NOT_C2g`).

---

## 4. Strategic Implications for `Candidate 101` (`s8s10-cdd101`)

- **Do NOT replace Pure-$F^+$ with `FrontCopyFanHistory` on eager `allAPP` nets (`[证伪]`):** `FrontCopyFanHistory` is provably broken on `allAPP` even in pure $\Lambda_{\le 2}$ (`RC2^3` diverges; `L_C2^4` violates `Apart` on real `ANN`). Pure-$F^+$'s invertible group structure (`rev` cancellation!) is **strictly necessary** whenever `dupPos >< app` is permitted.
- **High-Value Formal Target (`[开放]`):** Prove (in Lean 4!) whether `allLAPP + nfrc` unconditionally enforces `dupPos >< app == 0` AND makes singleton-Mark String-SLP equality under `FrontCopyFanHistory` 100% sound & complete on $\Lambda_{\le 2}$ — giving a **polynomial-time (`O(log u)` per collision via Jeż/AVL String-SLP!) zero-`rev` oracle** for the entire `allLAPP` $\Lambda_{\le 2}$ fragment, while clarifying the exact `allLAPP` vs `allAPP` $u$-cost tradeoff!

---

## 5. Deliverable Files

All artifacts are written exclusively in `d:\Documents\Google Gemini\Bookkeeping Research\sprint_22\01_lambda2_litmus_and_lineage\`:
- [`exp1_lambda2_litmus.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1_lambda2_litmus.py) — Exact lockstep `FrontCopyFanHistory` + `ResidualRequests` + `LS10FusedNet` simulator & 83-run $\Lambda_{\le 2}$ litmus suite.
- [`dissect_lambda2_counterexamples.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/dissect_lambda2_counterexamples.py) — Exact causal ancestry dissection of `RC2^3`, `RC2^4`, `L_C2^4`, `Salikhmetov`, plus live `FrontCopyFanHistory`-driven net execution.
- [`exp1b_placement_schedule_matrix.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1b_placement_schedule_matrix.py) — `allAPP` / `allLAPP` / `alt` $\times$ `fifo` / `lifo` / `dup_first` / `hybrid` matrix + 40 random $\Lambda_{\le 2}$ terms.
- [`exp1c_alllapp_redteam.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp1c_alllapp_redteam.py) — Targeted `allLAPP` red-team (20 attacks $\times$ 4 schedules + 100 random $\Lambda_{\le 2}$ terms $\times$ 2 schedules).
- [`exp2_wave4_lineage_tracer.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/exp2_wave4_lineage_tracer.py) — Full Wave 4 non-invasive lineage & `rev`-cancellation tracer across all 6 flagship families.
- [`build_results.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/build_results.py) — Canonical aggregator script.
- [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/results.json) — Complete consolidated structured JSON data (`676 KB`).
- [`report.md`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_22/01_lambda2_litmus_and_lineage/report.md) — This report.
