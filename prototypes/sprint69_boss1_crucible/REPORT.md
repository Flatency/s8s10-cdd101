# Sprint 69 — Track 69B1 Report: Safe-Eager/FIFO + High-Ray Quotient + Highway #4 Boss-1 Crucible

**Candidate:** `s8s10-cdd101` (Major v5.0 Unconditional Full-UTLC Boss-1 Probe)  
**Isolated Deliverable Folder:** `sprint_69/01_fifo_safe_eager_highray_boss1_crucible/`  
**Verification Oracle:** Exact `RationalNet` (`s8s10-cdd101/prototypes/fan_observability/BetaGeneral/general.py`) + Compiled Rust (`-C opt-level=3`, exact PR #9 §4 conservation `M_g == |T_g^final| + J_g` at every active gate!) — **`0` mismatches across `35,930` exact `RationalNet` steps, `8,998` exact three-valued `PN` checks, and `8,928+` compiled Rust runs (`7,964` Mode-2 runs + `112` scaling/cross-defense runs)**.

---

## 1. Executive Verdict — SHARP FOUR-WAY FALSIFICATION & COMPLEMENTARITY FRONTIER

Track 69B1 ruthlessly stress-tested BOTH surviving Boss-1 doors left open by Sprint 68 (`68G1`'s `FIFO`/`Safe-Eager` + `Mode 2`/`Mode 2+` door, AND `68B3`'s Highway #4 `SymbolicCombSolver` door) across **3 full batteries**, yielding **four decisive `[证伪]`/`[实测]` verdicts** and **one sharply narrowed `[开放]` frontier**:

| Hypothesis / Candidate Boss-1 Engine | Verdict | Exact Verified Witness & Headline Metric (`0` `RationalNet` Mismatches!) |
|---|---|---|
| **H1: "`FIFO + Mode 2` obeys `D_strahler^{1Q} <= 2` on all closed UTLC"** *(left open by `68G1`'s `3,500+` `FIFO` runs)* | **`[证伪]`** | **`LiftBand2_BlockedG_Casc(k=4)`** (`ast=229`, `LiftBand_2` + `0`-`LA` variable-blocked bump): hits **`STR = 4 (pn=4), 1Q = 16, W = 22`** at step `u = 265` (`Rat=340, 0mm`; `97` distinct `FIFO + M2` `STR >= 3` breaches in Rust!). Scaling to `k=8`: `W = 107`. *(Cured by Ideal `Mode 2+` (`STR = 0, ge1 = 3k + 8`), `Safe-Eager` (`STR = 1, W = 3k + 6`), AND Highway #4 (`W_h4 = 8` constant)!)* |
| **H2: "`Safe-Eager` (`+/-,HK > LA > LK,PK > PN > PA > LN`) or `Safe-Eager-CBV` + `Mode 2` / `Mode 2+` obeys `STR <= 2` & poly `[1, ∞)` PL"** | **`[证伪]`** | **`OpenBox2Lam_v3(k)`** (`3`-`λ` open-box cascade `λf.λg.λx. f (g (E (L FC x)))`): breaks BOTH `Safe-Eager (se_fifo) + Mode 2` AND `Safe-Eager-CBV (se_cbv) + Mode 2`, scaling **`STR = 2 -> 3 -> 4 -> 4 -> 6`**, **`pn_1Q = 8 -> 16 -> 32 -> 31 -> 67`**, **`W = 16 -> 21 -> 38 -> 34 -> 69`** (`k = 3..7`; `k=4, 5` `RationalNet`-verified past breach step, `0` mm!). Even under **Ideal `Mode 2+`**, `OpenBox2Lam_v3(k=4, 5)` explodes past `> 2,000` `[1, ∞)` PL pieces (`ge1 = 47 -> 108 -> 242 -> >2000`)! |
| **H3: "`68B3` Highway #4 (`SymbolicCombSolver`) crushes `68G1`'s `TinyChurchBF` `LIFO`/`Innermost` & `CascUTLC_BF` breaches"** | **`[实测]`** | **YES on ALL `TinyChurchBF` & `CascUTLC_BF` breaches!** Collapses `68G1`'s Ideal-`Mode 2+`-breaking `TinyChurchBF(k4,s3)[lifo]` to **`W_h4 = 7`** (`4,871` ops), collapses **`TinyChurchBF(k8,s8,w2,sc2)[lifo]`** from **`W_M2 = 521 -> W_h4 = 7` (`74.4×`)**, and collapses `CascUTLC_BF(k=1..10)[lifo & outer]` to **`W_h4 = 8` constant** (`16` jumps skipping `8,184` steps, `0` mm!). |
| **H4: "`68B3` Highway #4 (`SymbolicCombSolver`) handles arbitrary closed-UTLC `BF` combs in `O(poly(k))` width/ops"** | **`[证伪]`** | **BROKEN by SIX independent real closed-UTLC families (`jmp = 0`, exponential `W_h4`, `0` mm!)**: (1) `ThueMorseComb_BF(k=2..8)` (`W_h4 = 8 -> 14 -> 24 -> 42 -> 81 -> 130+ -> 226+`), (2) `FibComb_BF(k=3..9)` (`W_h4 = 8 -> 11 -> 14 -> 21 -> 31 -> 47 -> 74`), (3) `BFLW_SignedComb_v1(k=2..7)` (`W_h4 = 6 -> 10 -> 20 -> 36 -> 69 -> 130+`), (4) `OpenBox2Lam_v1(k=2..8)[outer]` (`W_h4 = 14 -> 32 -> 82 -> 199 -> 258+`), (5) `OpenBox2Lam_v3(k=3..5)[se_fifo]` (`W_h4 = 32 -> 82 -> 175+`), and (6) **`TinyChurchMixed_v0(k8,s8)[lifo]`** (`ast=157`, **simultaneously breaks Pure Highway #4 (`W_h4 = 130+`), Hybrid `H4 + M2` (`W_h4_m2 = 137`), AND Plain Mode 2 (`STR = 7, 1Q = 256, W = 319`)** under `LIFO`!). |
| **H5: "`Safe-Eager-DelayPN` (`+/-,HK > LA > LK,PK > PA > LN > PN`) + `Mode 2` (+ Generalized Multi-Gate Highway #4)"** | **`[开放]`** | Across **EVERY** curated Battery-A term, BOTH high-`k` breach ladders (`LiftBand2_BlockedG_Casc(2..8)` & `OpenBox2Lam_v3(2..8)`), AND ALL 12 full-horizon Battery-B/C breakers (`TinyChurchMixed_v0/v1`, `ThueMorse(8)`, `Fib(9)`, `BFLW_Signed(7)`, `OpenBox_v1(10)`), **`se_dpn + Mode 2` had ZERO (`0`) `STR >= 3` breaches** (`max STR = 2` on `FibComb_BF(9)` only; `STR = 1, pn_1Q <= 3` on every other family!). However, `W_table` still reached `131..227` (and `OpenBox2Lam_v3(4)[se_dpn]` hit `ge1 = 1,507` in Ideal `Mode 2+`), leaving asymptotic poly-width under `se_dpn` + Generalized `PieceSLP` Highway #4 **`[开放]`** for Wave 2. |

---

## 2. Battery A — Attacking `FIFO`, `Safe-Eager`, `Safe-Eager-CBV`, & `Safe-Eager-DelayPN` (`Mode 2` & Ideal `Mode 2+`)

### 2.1 Rust `-O3` Siege Summary (`8,928` runs, `7,964` Mode-2 runs, `0` M0/M2 hash mismatches, `143.43s`)

Executed [`safe_eager_fifo_crucible.rs`](./safe_eager_fifo_crucible.rs) across four attack vectors (`A-V1`: dummy-`λ` / `K`-guard / `C_2`-wrap / `0`-`LA` variable-blocked `BlockedG` combs & `BlockedG_TinyChurch`; `A-V2`: Track `68G3`'s `LiftBand_2` wrapping `BUMP_BF_1`, `Comb_BF(k)`, `G_n(SUBSET-SUM)`, `TinyChurchBF`; `A-V3`: genuine `Y`-combinator Scott-fuel & `Ω`-guarded delayed bumps, `NB_S509_Casc`, `OpenBox2Lam_v1..v6`; `A-V4`: `2,000` random adversarial ASTs + `2,500` Evo-FIFO + `2,500` Evo-SafeEager):

| Schedule (`Mode 2` High-Ray Clamp) | Priority Policy | Rust Mode-2 Siege Scope | Max `STR` (`pn`) | Max `1Q` | Max `W_table` | `STR >= 3` Count | Evo `STR` Histogram |
|---|---|---|---:|---:|---:|---:|---|
| **`fifo`** (`FIFO`) | Pure queue order | Curated + `1,000` Rnd + `2,500` Evo + Scaling | **`4 (4)`** *(ladder)* / `3 (3)` *(siege)* | `27` *(16 pn)* | `181` | **`97`** *(+scaling)* | `{0:1452, 1:904, 2:87, 3:57}` |
| **`se_fifo`** (`Safe-Eager`) | `+/-,HK > LA[FIFO] > LK,PK > PN > PA > LN` | Curated + `1,000` Rnd + `2,500` Evo + Scaling | **`6 (6)`** *(ladder)* / `4 (4)` *(siege)* | **`67`** *(67 pn)* | `180` | **`38`** *(+scaling)* | `{0:1640, 1:798, 2:51, 3:11}` |
| **`se_cbv`** (`Safe-Eager-CBV`) | `+/-,HK > LA[Inner] > LK,PK > PN > PA > LN` | Curated + Top Cross-Sched + Scaling | **`6 (6)`** *(ladder)* / `4 (4)` *(siege)* | **`67`** *(67 pn)* | `180` | **`16`** *(+scaling)* | — |
| **`se_dpn`** (`Safe-Eager-DelayPN`) | `+/-,HK > LA[FIFO] > LK,PK > PA > LN > PN` | Curated + Scaling + Full-Horizon Matrix | **`2 (2)`** *(Fib9)* / **`1 (1)`** *(all Battery A)* | `27` *(5 pn)* | `227` | **`0`** | — |

*(Note: `1,000` random adversarial-atom ASTs yielded `{0:987, 1:13}` on `FIFO` and `{0:956, 1:44}` on `Safe-Eager` — `0` random breaches; ALL `FIFO` and `Safe-Eager` `STR >= 3` breaches required adversarial algebraic synthesis!)*

### 2.2 Mirror-Dual High-`k` Breach Ladders (`[实测]` + `[证伪]`, `0` M0/M2 Hash Mismatches)

Strikingly, the two new Battery-A falsifiers are **exact scheduling mirror-duals**:

| Family & `k` | `ast` | `FIFO + M2` (`STR / pn_1Q / W @step`) | `se_fifo + M2` (`STR / pn_1Q / W @step`) | `se_cbv + M2` (`STR / pn_1Q / W @step`) | `se_dpn + M2` (`STR / pn_1Q / W @step`) | Exact `RationalNet` Verification (`0` mm!) |
|---|---:|---|---|---|---|---|
| `LiftBand2_BlockedG_Casc(k=2)` | 189 | `2 / 5 / 12 @165` | `1 / 2 / 12 @160` | `1 / 2 / 12 @160` | `1 / 2 / 12 @160` | — |
| `LiftBand2_BlockedG_Casc(k=3)` | 209 | **`3 / 8 / 15 @215`** | `1 / 2 / 15 @204` | `1 / 2 / 15 @204` | `1 / 3 / 15 @204` | `fifo: u=260, STR=3, 1Q=8, W=15 (0mm)` |
| **`LiftBand2_BlockedG_Casc(k=4)`** | **229** | **`4 / 16 / 22 @265`** | `1 / 2 / 19 @248` | `1 / 2 / 19 @248` | `1 / 2 / 18 @248` | **`fifo: u=340, STR=4, 1Q=16, W=22 (0mm)`** |
| `LiftBand2_BlockedG_Casc(k=5)` | 249 | **`3 / 9 / 32 @315`** | `1 / 3 / 21 @298` | `1 / 3 / 21 @298` | `1 / 3 / 21 @298` | `fifo: u=360, STR=3, 1Q=9, W=32 (0mm)` |
| `LiftBand2_BlockedG_Casc(k=6)` | 269 | **`3 / 9 / 35 @365`** | `1 / 2 / 24 @342` | `1 / 2 / 24 @342` | `1 / 2 / 24 @342` | — |
| `LiftBand2_BlockedG_Casc(k=7)` | 289 | **`3 / 9 / 58 @415`** | `1 / 3 / 27 @392` | `1 / 3 / 27 @392` | `1 / 3 / 27 @392` | — |
| `LiftBand2_BlockedG_Casc(k=8)` | 309 | **`3 / 9 / 107 @465`** | `1 / 2 / 30 @436` | `1 / 2 / 30 @436` | `1 / 2 / 30 @436` | — |
| `OpenBox2Lam_v3(k=3)` | 166 | `1 / 2 / 23 @247` | **`2 / 8 / 16 @242`** | **`2 / 8 / 16 @242`** | `1 / 2 / 24 @248` | — |
| `OpenBox2Lam_v3(k=4)` | 194 | `1 / 2 / 52 @346` | **`3 / 16 / 21 @347`** | **`3 / 16 / 21 @347`** | `1 / 2 / 52 @347` | **`se_fifo & se_cbv: u=380, STR=3, 1Q=16, W=21 (0mm)`** |
| **`OpenBox2Lam_v3(k=5)`** | **222** | `1 / 2 / 116 @499` | **`4 / 32 / 38 @494`** | **`4 / 32 / 38 @494`** | `1 / 2 / 117 @500` | **`se_fifo & se_cbv: u=520, STR=4, 1Q=32, W=38 (0mm)`** |
| `OpenBox2Lam_v3(k=6)` | 250 | `1 / 2 / 145 @742` | **`4 / 31 / 34 @743`** | **`4 / 31 / 34 @743`** | `1 / 2 / 145 @743` | — |
| **`OpenBox2Lam_v3(k=7)`** | **278** | `1 / 2 / 103 @1183` | **`6 / 67 / 69 @1178`** | **`6 / 67 / 69 @1178`** | `1 / 2 / 103 @1184` | — |
| `OpenBox2Lam_v3(k=8)` | 306 | `1 / 2 / 73 @2002` | **`5 / 62 / 65 @2003`** | **`5 / 62 / 65 @2003`** | `1 / 2 / 73 @2003` | — |

*(Also verified full-horizon exact Rust-vs-Python `PN` hash parity (`hash_ok = True, 0 mm`): `fa_f9_v7_k5s3_d5w1_t0wr5[fifo]` (`u=800/800, STR=3, pn_1Q=8, W=15`) and `fa_f8_v2_k4s5_d4w2_t7wr7[se_fifo]` (`u=420, STR=3, pn_1Q=16, W=22`).)*

### 2.3 Ideal Infinite-Oracle `Mode 2+` Verdict on Battery-A Breakers (`[实测]`, `0` Mismatches)

| Witness & Schedule | `u` (`RatNet`) | Ideal `M2+` `STR / 1Q / W` | `canon(max_pcs / ge1 / y1_bits)` | Stop Reason | Diagnosis |
|---|---:|---|---|---:|---|
| `LiftBand2_BlockedG_Casc(k=2..4)[fifo]` | `350..450` (`220..240`) | `0 / 2 / 3` | `15..21` / **`14..20`** (`3k+8`) / `74..78b` | `completed` | **Hitchhiker Leak cured by Ideal `M2+`!** |
| `LiftBand2_BlockedG_Casc(k=3)[se_dpn]` | `400` (`220`) | `1 / 3 / 4` | `181` / `179` / `300b` | `completed` | Bounded |
| `OpenBox2Lam_v3(k=3)[se_fifo]` | `420` (`240`) | `0 / 2 / 2` | `48` / **`47`** / `66b` | `completed` | Exponential `[1, ∞)` PL growth starts! |
| **`OpenBox2Lam_v3(k=4)[se_fifo]`** | `324` (`260`) | `0 / 2 / 2` | `109 -> >2000` / **`108 -> >2000`** | **`pl_exceeded_2000`** | **Even Ideal `M2+` explodes on `[1, ∞)`!** |
| **`OpenBox2Lam_v3(k=5)[se_fifo]`** | `471` (`260`) | `0 / 2 / 2` | `243 -> >2000` / **`242 -> >2000`** | **`pl_exceeded_2000`** | **Even Ideal `M2+` explodes on `[1, ∞)`!** |
| **`OpenBox2Lam_v3(k=4)[se_cbv]`** | `324` (`260`) | `0 / 2 / 2` | `130 -> >2000` / **`129 -> >2000`** | **`pl_exceeded_2000`** | **Breaks `Safe-Eager-CBV + Ideal M2+` PL!** |
| **`OpenBox2Lam_v3(k=4)[se_dpn]`** | `500` (`220`) | `1 / 4 / 18` | **`1,511` / `1,507`** / `2,718b` | `completed` | **Massive `[1, ∞)` PL even under `se_dpn`!** |
| `OpenBox2Lam_v3(k=4)[fifo]` | `500` (`220`) | `0 / 2 / 3` | `42` / `41` / `62b` | `completed` | Mild under `FIFO + Ideal M2+` |

---

## 3. Battery B — `68B3` Highway #4 & Hybrid `Highway #4 + Mode 2` vs ALL `68G1` Breaches (`[实测]`)

Every single run was cross-verified in lockstep against exact `RationalNet` (`0` mismatches!) and checked for exact `PN`-trace parity between Pure Highway #4, Hybrid `Highway #4 + Mode 2`, and Flat `FusedDetLCRangeTable`:

| `68G1` Breach Witness & Schedule | `68G1` M2 / M2+ Baseline | **Pure Highway #4** `W_h4 / ops_h4` (`jumps`, `skip`, `ms`) | **Hybrid `H4 + M2`** `W / ops_tot` (`clamps`, `ms`) | `RatNet` / MM | Battery-B Verdict |
|---|---|---|---|:---:|---|
| **`TinyChurchBF(k4,s3,w1,sc1)[lifo]`** | `M2: STR=3, W=19` / **`M2+: STR=3, W=9`** | **`W = 7`** / `4,871` (`8 jmp`, `46 skip`, `520ms`) | **`W = 9`** / `8,465` (`46 cl`, `913ms`) | `280 / 0` | **CRUSHED (`O(1)` width!)** |
| **`TinyChurchBF(k4,s4,w2,sc1)[lifo]`** | `M2: STR=3, W=33` / **`M2+: ge1=1,614`** | **`W = 7`** / `5,754` (`8 jmp`, `34 skip`, `556ms`) | **`W = 10`** / `10,465` (`53 cl`, `958ms`) | `240 / 0` | **CRUSHED (`O(1)` width!)** |
| **`TinyChurchBF(k8,s8,w2,sc1)[lifo]`** | **`M2: STR=7, 1Q=256, W=396`** | **`W = 7` (`56.6×`)** / `7,923` (`8 jmp`, `514 skip`, `880ms`) | **`W = 14`** / `13,812` (`73 cl`, `912ms`) | `220 / 0` | **CRUSHED (`56.6×`!)** |
| **`TinyChurchBF(k8,s8,w2,sc2)[lifo]`** | **`M2: STR=7, 1Q=256, W=521`** | **`W = 7` (`74.4×`)** / `6,284` (`16 jmp`, `2,040 skip`, `434ms`) | **`W = 14`** / `12,559` (`74 cl`, `988ms`) | `220 / 0` | **CRUSHED (`74.4×`!)** |
| **`TinyChurchBF(k8,s8,w2,sc1)[inner]`** | **`M2: STR=7, 1Q=256, W=396`** | **`W = 7` (`56.6×`)** / `7,916` (`8 jmp`, `514 skip`, `796ms`) | **`W = 14`** / `14,473` (`73 cl`, `954ms`) | `220 / 0` | **CRUSHED (`56.6×`!)** |
| `CascUTLC_BF(k=1..10)[lifo]` | `Flat: W = 4..1,030` | **`W = 8` CONSTANT** / `2,882..9,750` (`16 jmp`, `8,184 skip`, `979ms`) | `W = 10..37` (`3k+7`) / `56,421` (`k=10`) | `1,160 / 0` | **CRUSHED (`O(1)` width!)** |
| `CascUTLC_BF(k=1..10)[outer]` | `M2: STR=3..4` (`k=4..6`) | **`W = 8` CONSTANT** / `3,330..10,568` (`16 jmp`, `8,184 skip`, `816ms`) | `W = 10..61` / `28,946` (`k=10`) | `1,160 / 0` | **CRUSHED (`O(1)` width!)** |
| `OpenBox2Lam_v1(k=2..4)[outer]` | `M2: STR=2..4, W=13..27` | `W = 14 -> 32 -> 82` (`0 jmp`, `== Flat!`) | `W = 13 -> 17 -> 28` | `600 / 0` | **H4 FAILS (`jmp = 0`!)** |
| **`OpenBox2Lam_v1(k=5..10)[outer]`** | **`M2: STR=5..6, W=39..124`** | **`W = 199` (`k=5`), `timeout > 2.5s` (`k=5..10`, `W=258+` at `k=8`, `0 jmp`)** | `W = 40 -> 55 -> 69 -> 87` (`to` at `k>=7`) | `680 / 0` | **BREAKS PURE H4 & H4+M2!** |

**Key Structural Takeaway (`[实测]`):** Highway #4 (`68B3`) **completely obliterates** EVERY `TinyChurchBF` (`LIFO`/`Innermost`) and `CascUTLC_BF` (`LIFO`/`Outermost`) breach because those wire DAGs still satisfy exact single-base conjugate self-similarity `L ; G ; M ; G ; R` (`W_h4 = 7..8` constant!). Conversely, **`OpenBox2Lam_v1[outer]` evades Highway #4 completely (`jmp = 0`)** because its 2-`λ` open-box wires break `CombDesc`'s pure zero-ray conjugate split!

---

## 4. Battery C — Red-Team Siege to BREAK Highway #4 on Real Closed UTLC (`[证伪]` + `[实测]`)

We attacked `68B3`'s `SymbolicCombSolver` with **7 adversarial real closed-UTLC families** (`73` runs, `0` `RationalNet` mismatches) — **SHATTERING Highway #4 exponentially across 6 families**, while also uncovering a surprising positive survival boundary!

### 4.1 Highway-#4 Breakers (`jmp = 0`, Exponential `W_h4 == W_flat`, `0` Mismatches!)

| Adversarial Family | `k` / Instance | Sched | Pure **Highway #4** `W_h4` (`ops`, `jmp`, `ms`) | Flat Baseline `W_flat` | **Hybrid `H4 + M2`** `W_h4_m2` | Full-Horizon **`se_dpn + M2`** (`STR / pn_1Q / W`) | `RatNet` / MM |
|---|---|---|---:|---:|---:|---|:---:|
| **C1: `ThueMorseComb_BF(k)`** (`BUMP_BF_1`+`BUMP_BF_2` mutual rec) | `k = 2, 3, 4, 5, 6, 7, 8` | `fifo` | **`8 -> 14 -> 24 -> 42 -> 81 -> 130*(to) -> 226*(to)`** (`0 jmp`) | `7 -> 13 -> 23 -> 41` | `16 -> 20 -> 24 -> 28 -> 32 -> 38 -> 40` (`4k+8`!) | `k=8`: **`1 / 2 / 131`** | `1,190 / 0` |
| **C1: `ThueMorseComb_BF(k=6)`** | `k = 6` | `lifo` | **`81`** (`16,369 ops`, `0 jmp`, `1,393ms`) | — | `32` | `k=6`: `0 / 1 / 32` | `180 / 0` |
| **C2: `FibComb_BF(k)`** (Aperiodic Fibonacci 2-bump comb) | `k = 3..9` | `fifo` | **`8 -> 11 -> 14 -> 21 -> 31 -> 47 -> 74`** (`0 jmp`) | `7 -> 10 -> 13 -> 20` | `17 -> 20 -> 23 -> 27 -> 29 -> 35 -> 46` | `k=9`: **`2 / 5 / 62`** | `1,190 / 0` |
| **C3b: `SS_AltCasc(pow2p1)`** (`SUBSET-SUM` + alternating `BUMP_BF_2`) | `n = 4, 5, 6` | `fifo` | **`42 -> 44 -> 96`** (`23,255 ops`, `1,881ms`) | `33 -> 71` | `20 -> 53 -> 54` | `n=6`: **`1 / 2 / 101`** | `540 / 0` |
| **C4b: `BFLW_SignedComb_v1(k)`** (`BUMP_BF_1` / `BUMP_BF_1^{-1}` signed alt) | `k = 2..7` | `fifo` | **`6 -> 10 -> 20 -> 36 -> 69 -> 130*(to)`** (`0 jmp`) | `6 -> 10 -> 19 -> 35` | `18 -> 22 -> 26 -> 30 -> 35 -> 51` | `k=7`: **`1 / 3 / 86`** | `960 / 0` |
| **C6a: `TinyChurchMixed_v0(k4/k8)`** *(Thue-Morse triple in TinyChurch!)* | **`(k8, s8)`** (`ast=157`) | **`fifo`** | **`126*(to)`** (`18,176 ops`, `0 jmp`, `2,510ms`) | — | **`10`** (`21,783 ops`) | **`1 / 2 / 78`** | `220 / 0` |
| **C6a: `TinyChurchMixed_v0(k8,s8)`** *(**TRIPLE BREAKER!!**)* | **`(k8, s8)`** (`ast=157`) | **`lifo`** | **`130*(to)`** (`18,176 ops`, `0 jmp`, `2,551ms`) | `M2(lifo): STR=7, 1Q=256, W=319` | **`137`** (`30,502 ops` — **BREAKS H4+M2 TOO!**) | `se_dpn`: **`1 / 2 / 78`** *(cured by schedule!)* | `220 / 0` |
| **C7: `OpenBox2Lam_v3(k=3..6)`** | `k = 3, 4, 5, 6` | `se_fifo` | **`32 -> 82 -> 175*(to) -> 84*(to)`** (`0 jmp`) | `31 -> 82` | `16 -> 22 -> 39 -> 35` | `se_dpn`: **`1 / 2 / 40..81`** | `720 / 0` |

*(Asterisk `*(to)` indicates Highway #4 hit the `2.5s` per-run time cap mid-blowup, strictly lower-bounding unconstrained `W_h4`!)*

### 4.2 Surprising Positive Survivals of Highway #4 (`[实测]`, `0` Mismatches!)

Equally important for Boss-1 science: **Highway #4 SURVIVED** four tough single-base attacks that we expected might break it:
- **C3a: Pure Homogeneous Irregular-Weight `SUBSET-SUM` (`SS_Casc`)**: Across `pow2p1_n4..n7` (`[1, 3, 7, 17, 37, 81, 167]`), `prime_n5..n6` (`[2, 3, 5, 7, 11, 13]`), and `overlap_fib6` (`[1, 1, 2, 3, 5, 8]`) under **BOTH `FIFO` AND `LIFO`**, Highway #4 held **`W_h4 = 5..8`** (`ops = 4,133..7,648`, `8` jumps, `< 0.8s`)! Because all copies shared ONE base bump `BUMP_BF_1`, `CombDesc("tree")` + `FixedGermJump` compressed every single one!
- **C4a: Uniform `BFLW_CommComb_v0(k=2..7)`**: Nested BFLW commutator `[U, V]` as a single base bump stayed strictly **`W_h4 = 18..19` constant** (`8` jumps, `< 1.0s` at `k = 7`)!
- **C5: Uniform `NonStatDouble_v0/v1/v2(k=3..7)`**: Even with opposite-slope double-bump motifs (`BUMP_BF_1 + L^2(BUMP_BF_1^{-1})`, `BUMP_BF_1 + L(BUMP_BF_2)` stride `5`, and stride `3` + extra `BUMP_BF_2` in `F_0`), Highway #4 stayed strictly **`W_h4 = 7..16` constant** (`4..8` jumps, `< 1.4s`)!
- **C6b: `TinyChurchMixed_v1(k4/k8)`** (single-base `BUMP_BF_1 + L(BUMP_FC)` motif inside `TinyChurch`): Pure Highway #4 held **`W_h4 = 7` constant** under BOTH `FIFO` AND `LIFO` (`8` jumps, `< 1.0s`) — **whereas Hybrid `H4 + M2[lifo]` regressed to `W = 259`** (and plain `M2[lifo]` hit `STR = 7, 1Q = 256, W = 774`) because `Mode 2`'s non-trivial high-ray clamping rewrote the comb wrapper and blinded Highway #4's free-group canonicalizer!
- **C7: `LiftBand2_BlockedG_Casc(k=3..6)[fifo]`** (Battery A's `FIFO + Mode 2` `STR = 4` breaker!): Pure Highway #4 crushed it to **`W_h4 = 8` constant** (`8` jumps, `~1.0s`)!

**Exact Failure Mechanism of Highway #4 (`[实测]`):** Highway #4 (`68B3`) is strictly a **1-nonterminal self-similar comb recognizer** (`L ; G ; M ; G ; R` with identical sub-gate `G`). Any **2-nonterminal mutually recursive / heterogeneous comb** (`Thue-Morse`, `Fibonacci`, `Signed BFLW`, `SS_AltCasc`, `TinyChurchMixed_v0`) or **multi-`λ` open-box wrapper** (`OpenBox2Lam_v1/v3`) defeats `_detect_doubling` / `_split_conjugate_pair` (`jmp = 0`) and drops Highway #4 straight back to exponential `Ω(2^k)` flat-table blowup!

---

## 5. Exact `RationalNet`-Verified Headline Witness ASTs (De Bruijn JSON)

1. **`FIFO + Mode 2` Breaker (`STR = 4, pn_1Q = 16, W = 22` at `u = 265`, `RatNet 340/340, 0mm`):**  
   `LiftBand2_BlockedG_Casc(k=4)` (`ast = 229`)
   ```json
   [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[14,[[15,[1,0]]]]],[16,0]]],[15,0]]],[14,0]]],[13,0]]],[[1,[11,0]]]]],[[1,[[4,1],0]]]]],[[1,[[4,1],0]]]]],[[1,[[4,1],0]]]]],[[5,[[4,5],0]]]]],[7,0]]],[6,0]]],[5,0]]],3]],[[[[[[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[1,[1,0]]]]],[0]]],[0]]],[0]],[0]],0]],[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]]]],[[0,0]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]
   ```

2. **`Safe-Eager` & `Safe-Eager-CBV` (`Mode 2` & Ideal `Mode 2+`) Breaker (`STR = 4, pn_1Q = 32, W = 38` at `u = 494`, `RatNet 520/520, 0mm`; `k=7 -> STR = 6, pn_1Q = 67, W = 69`; Ideal `M2+ > 2,000` `[1, ∞)` PL pieces):**  
   `OpenBox2Lam_v3(k=5)` (`ast = 222`)
   ```json
   [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[17,[[18,[1,0]]]]],[20,0]]],[19,0]]],[18,0]]],[17,0]]],[16,0]]],[[[[1,[0]],[0]],[14,0]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[8,2],[7,[[8,2],1]]],0]]]]]],[9,0]]],[8,0]]],[7,0]]],[6,0]]],[5,4]]],[[[[2,[1,[5,[[6,4],0]]]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]
   ```

3. **Pure Highway #4 (`FIFO` & `LIFO`) Breaker (`W_h4 = 81` at `k=6`, `226+` at `k=8`, `jmp = 0`, `0mm`):**  
   `ThueMorseComb_BF(k=6)` (`ast = 302`)
   ```json
   [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[27,[[28,[1,0]]]]],[30,0]]],[29,0]]],[28,0]]],[27,0]]],[26,0]]],[25,0]]],[[2,[23,[23,0]]]]]],[[2,[[12,3],0]]]]],[[2,[[11,1],0]]]]],[[2,[[11,3],0]]]]],[[2,[[10,1],0]]]]],[[2,[[10,3],0]]]]],[[2,[[9,1],0]]]]],[[2,[[9,3],0]]]]],[[2,[[8,1],0]]]]],[[2,[[8,3],0]]]]],[[2,[[7,1],0]]]]],[[8,[[7,9],0]]]]],[[8,[[6,7],0]]]]],[11,0]]],[10,0]]],[9,0]]],[8,0]]],[7,0]]],[6,5]]],[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]
   ```

4. **Simultaneous Triple Breaker under `LIFO` (Breaks Pure H4 `W=130+`, Hybrid H4+M2 `W=137`, AND Plain M2 `STR=7, 1Q=256, W=319` — YET Crushed to `STR=1, pn_1Q=2, W=77..78` by `FIFO`/`Safe-Eager`/`se_dpn` + `M2`!):**  
   `TinyChurchMixed_v0(k8, s8)` (`ast = 157`)
   ```json
   [[[[[[[[[2,[1,[[0,[[[[[[[0,[7,3]],[[3,[[4,2],0]]]],[[2,[[4,3],0]]]]]]]]]]]],[[[[0,[3,[[[1,0]]]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]],[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]]]]],[[[[[[0,0]],[[[[0,0]],[[[5,5],[[3,[5,[5,0]]]]],0]]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]
   ```

5. **Signed `BFLW` Commutator & Aperiodic Fibonacci Highway-#4 Breakers (`jmp = 0`, `0mm`):**  
   - `BFLW_SignedComb_v1(k=6)` (`ast = 308`, `W_h4 = 69`; `k=7 -> 130+`):
     ```json
     [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[29,[[30,[1,0]]]]],[32,0]]],[31,0]]],[30,0]]],[29,0]]],[28,0]]],[27,0]]],[[2,[25,[25,0]]]]]],[[2,[[12,3],0]]]]],[[2,[[11,1],0]]]]],[[2,[[11,3],0]]]]],[[2,[[10,1],0]]]]],[[2,[[10,3],0]]]]],[[2,[[9,1],0]]]]],[[2,[[9,3],0]]]]],[[2,[[8,1],0]]]]],[[2,[[8,3],0]]]]],[[2,[[7,1],0]]]]],[[8,[[7,9],0]]]]],[[8,[[6,7],0]]]]],[13,0]]],[12,0]]],[11,0]]],[10,0]]],[9,0]]],[8,7]]],1]],1]],[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]
     ```
   - `FibComb_BF(k=8)` (`ast = 293`, `W_h4 = 47`; `k=9 -> 74`, `se_dpn + M2 -> STR=2, pn_1Q=5`):
     ```json
     [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[26,[[27,[1,0]]]]],[29,0]]],[28,0]]],[27,0]]],[26,0]]],[25,0]]],[24,0]]],[23,0]]],[[1,[21,[21,0]]]]]],[[1,[[8,2],0]]]]],[[1,[[8,2],0]]]]],[[1,[[8,2],0]]]]],[[1,[[8,2],0]]]]],[[1,[[8,2],0]]]]],[[1,[[8,11],0]]]]],[[10,[[8,11],0]]]]],[[1,[2,0]]]]],[[1,[2,0]]]]],[[1,[2,0]]]]],[[1,[2,0]]]]],[[1,[2,0]]]]],[[1,[2,0]]]]],[[1,[2,0]]]]],[7,6]]],[6,5]]],[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]
     ```

---

## 6. Strategic Synthesis & Open Frontier (`[开放]`) for Major v5.0 Boss-1

1. **Neither Naive `FIFO`/`Safe-Eager + Mode 2` NOR 1-Nonterminal Highway #4 ALONE Solves Full-UTLC Boss-1 (`[证伪]`):**
   - `FIFO + Mode 2` falls to `LiftBand2_BlockedG_Casc(k=4)` (`STR = 4, pn_1Q = 16`).
   - `Safe-Eager` & `Safe-Eager-CBV` (`Mode 2` AND Ideal `Mode 2+`) fall to `OpenBox2Lam_v3(k=4..7)` (`STR = 6, pn_1Q = 67`, `> 2,000` `[1, ∞)` PL pieces).
   - Pure 1-nonterminal Highway #4 falls to 2-nonterminal mutually recursive combs (`ThueMorseComb_BF`, `FibComb_BF`, `BFLW_SignedComb_v1`, `TinyChurchMixed_v0`) and multi-`λ` open boxes (`OpenBox2Lam_v1/v3`).
2. **Yet a Remarkable Schedule + Quotient + Grammar Synergy Survives (`[开放]`):**
   - **`Safe-Eager-DelayPN` (`+/-,HK > LA > LK,PK > PA > LN > PN`) + `Mode 2`** recorded **`0` `STR >= 3` breaches** across **ALL** tested witnesses across ALL THREE batteries (including EVERY `FIFO` breaker, EVERY `Safe-Eager`/`CBV` breaker, EVERY `68G1` breach, AND EVERY Battery-C Highway-#4 breaker!).
   - **Next Wave-2 Probes (`[开放]`):**
     1. Run a dedicated `10,000+`-term evolutionary siege specifically targeting `Safe-Eager-DelayPN + Mode 2` (and inspect its `W_table` scaling on `OpenBox2Lam_v3` & `TinyChurchBF` where `W` hit `145..227` and Ideal `M2+` hit `ge1 = 1,507`).
     2. Generalize Highway #4 from 1-nonterminal `CombDesc` to a **Multi-Nonterminal Affine-Shift Grammar (`PieceSLP` / mutually recursive comb solver)** so `Thue-Morse`, `Fibonacci`, `Signed BFLW`, and `TinyChurchMixed_v0` all collapse to `O(poly(k))` even under arbitrary `LIFO` schedules!

---

## 7. Artifact Index

- [safe_eager_fifo_crucible.rs](./safe_eager_fifo_crucible.rs) — Zero-dependency Safe-Rust (`-O3`) Battery-A engine (`8,928` runs, `7,964` Mode-2 runs, 4 schedules, `0` hash mismatches, PR #9 §4 conservation).
- [boss1_crucible_suite.py](./boss1_crucible_suite.py) — Python exact `RationalNet` (`35,930` steps / `8,998` `PN` checks / `0` mismatches), fast `O(|f|+|g|)` Ideal `Mode 2+` oracle, Battery B (`Highway #4` + Hybrid `H4 + M2` vs `68G1`), and Battery C (7-family Highway-#4 red-team siege).
- [cross_defense_check.py](./cross_defense_check.py) — Full-horizon 5-schedule (`fifo`, `se_fifo`, `se_cbv`, `se_dpn`, `lifo`) Mode-2 cross-defense matrix.
- `rust_battery_a.json` — Raw Rust Battery-A siege output (summarized in `boss1_crucible_results.json`).
- [boss1_crucible_results.json](./boss1_crucible_results.json) — Unified structured JSON covering Batteries A, B, C, scaling ladders, Ideal `Mode 2+`, and full-horizon cross-defense matrix.
- [REPORT.md](./REPORT.md) — This technical report.
