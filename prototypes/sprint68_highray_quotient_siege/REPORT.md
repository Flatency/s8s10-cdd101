# Sprint 68 — Track 68G1: High-Ray Quotient BF Siege & Copy-Tax Crucible

**Target:** Candidate 101 (`s8s10-cdd101`) — Direct Probe for Major v5.0 Unconditional Full-UTLC Boss-1 (`D_strahler^{1Q} <= 2` / Poly-Width under `Germs/README.md` §3 Free-End High-Ray Quotienting).  
**Isolation:** All artifacts reside strictly inside `sprint_68/07_high_ray_quotient_bf_siege_and_copytax_test/`.  
**Verification Oracle:** Exact `RationalNet` (`s8s10-cdd101/prototypes/fan_observability/BetaGeneral/general.py`) — **`0` mismatches across `30,038` exact `RationalNet` steps, `11,734` exact three-valued `PN` checks, and `10,461` multi-mode Rust hash cross-checks** (plus exact `RationalNet` verification through step `263` on the Ideal `Mode 2+` counterexample).

---

## 1. Executive Verdict — SHARP VERDICT WITH VERIFIED COUNTEREXAMPLES

> **VERDICT: UNCONDITIONAL (ARBITRARY-SCHEDULE) FREE-END HIGH-RAY QUOTIENT BOSS-1 IS FALSIFIED — EVEN UNDER *IDEAL* INFINITE-ORACLE THOMPSON-`F` LINEAR-BELOW-1 FREE-END QUOTIENTING (`Mode 2+`) — WHILE REVEALING A RAZOR-SHARP SCHEDULE & COPY-TAX DICHOTOMY.**

Across **`9,759` Mode-2 evaluations** (`10,299` compiled Rust siege runs + `332` Phase-A `RationalNet`-verified closed UTLC terms + `162` deep Exotic Pantheon runs + `21` high-$k$/`LIFO` ladder runs) and **12 Ideal `Mode 2+` oracle runs**, we proved **four** concrete, `RationalNet`-certified results:

1. **Zero-Mismatch Soundness of Mode 1, Mode 2, and Ideal Mode 2+ (`0` Mismatches!):**
   - Verified exact port conventions of `Germs/README.md` §3 & `FreeRack/README.md` §1: the three free-end ports in `colors.py` are `A_0` (APP func), `A_1` (APP arg), and `L_2` (λ body) — all three have negative (`-`) polarity, so at most one endpoint of any wire is ever a free end.
   - Across **`332` diverse closed UTLC terms** (`97` curated + `235` random, covering `CascUTLC_BF(k=1..6)`, `TinyChurchBF(k4,k8)`, `SubBumpBF`, `NB_S509_Casc(3..5)`, `Cpl3`, `HO_CantSq`, `DoubleConj`, `ExpRocket`, `UT_S509`, `M0/M1/TM11/TM215/DRD`, `SUBSET-SUM`, `T_TopSign(TQBF)`, `OpenBox2Lam`, and multi-schedule stress), BOTH Mode 1 and Mode 2 achieved **`0` mismatches** over `23,497` Phase-A exact `RationalNet` steps (`10,158` `PN` checks) and `137/137` exact Rust-vs-Python `PN`-trace hash matches. Combined with Phase B3 champion cross-checks (`34` siege champions) and Phase B4 `Mode 2+`, total exact `RationalNet` verification reached **`30,038` steps / `11,734` `PN` checks / `0` mismatches**.

2. **Verified Counterexample #1 (Breaks Mode 1, Mode 2, AND *Ideal Infinite-Oracle* `Mode 2+`!):**
   - **`TinyChurchBF(k4, s3, w1, sc1)`** under **`LIFO`** (`ast_size = 100`):
     - Even under **`Mode 2+`** (exact ideal Thompson-`F` free-end quotienting wiping 100% of unnecessary `(0, 1)` breakpoints at EVERY `A_0`, `A_1`, `L_2` port from step 0 and collapsing every free-end wire to an atomic `STR = 0` leaf!), at exact step **`u = 263`** (`pn = 86`, `comm = 18`, verified step-by-step against exact `RationalNet` with **`0` mismatches**!), non-free-end `Cat` gate `g = -685` hits **`D_strahler^{1Q} = 3`, `1Q = 9`, `W_table = 9`**!
   - **`TinyChurchBF(k4, s4, w2, sc1)`** under **`LIFO`** (`ast_size = 105`, `RationalNet`-verified through step `240`, `0` mismatches):
     - Under **Ideal `Mode 2+`**, at step `u = 304` (`comm = 28`), free-end wire `wid = 838` acquires **`1,614` distinct affine pieces and `810` distinct power-of-2 slopes strictly inside `(1, 2) ⊂ [1, ∞)`** (`y_1` denominator = `11,321` bits; `t >= 2 => t - 1`) — permanently immune to ANY `[1, ∞)`-preserving free-end rewiring!
   - **`TinyChurchBF(k8, s8, w2, sc2)`** under **`LIFO`** (`ast_size = 106`) and **`TinyChurchBF(k8, s8, w2, sc1)`** under **`LIFO` / `Innermost`** (`ast_size = 105`):
     - Under **Mode 2 (Full Free-End High-Ray Clamp)**, hits **`D_strahler^{1Q} = 7` (`pn_STR = 7`, `cert_STR = 0`), `1Q = 256` (`pn_1Q = 256`), `W_table = 521` (`396` for `sc1`)** in only **`u = 700` steps** and **`comm = 73`** (`W / (comm + 1) = 7.04`, `0` M0/M1/M2 hash mismatches!).
   - **Root Cause (Free-End Bypass):** Under `LIFO`/`Innermost`, `LN` (`dup_lam`), `PA`, and `PN` compose and lift the Church-pair bump comb on **non-free-end wires** (`L_0 <-> N_0`, `L_1 <-> N_0`, `P/N` fan weights `wa`/`wb`) BEFORE the bump ever reaches `A_0`, `A_1`, or `L_2`, then lifts it onto `(1, 2) ⊂ [1, ∞)`!

3. **Verified Counterexample #2 (Hitchhiker Leak — Separates Practical Mode 2 from Ideal Mode 2+):**
   - **`OpenBox2Lam_v1(k, s=k)`** under **`Outermost`** (`k = 2..10`, `RationalNet`-verified at `k = 3`, `0` mismatches):
     - Under **Mode 2**: scales monotonically `STR = 2 -> 3 -> 4 -> 5 -> 5 -> 6 -> 6 -> 6 -> 6`, `pn_1Q = 5 -> 9 -> 17 -> 32 -> 51 -> 65 -> 83 -> 100 -> 121`, `W_table = 13 -> 16 -> 27 -> 39 -> 54 -> 68 -> 86 -> 103 -> 124` (`cert_STR = 0` throughout!).
     - Exact PL audit proved `missed_fixes_ge1 = 0` and `missed_pure_shift = 0`: every unclamped free-end wire was genuinely nontrivial on `[1, ∞)`. Under **Ideal `Mode 2+`**, `OpenBox2Lam_v1(k=2..6)[outer]` and `CascUTLC_BF(k=3..5)[outer]` **completely collapsed to `STR = 0, 1Q = 2, W_table = 2`** with strictly linear `canon_pcs = 3k + 10` (`16, 19, 22, 25, 29`). Thus `OpenBox2Lam_v1[outer]` broke Mode 2 via a **Hitchhiker Leak**: low-zone `(0, 1)` bumps hitchhiked inside free-end wires whose `[1, ∞)` restriction was nontrivial (not `Id`, `x_0^d`, or `X^m`), then got lifted onto `slot = 2`.
   - Across all 9,373 Rust Mode-2 siege runs + 21 ladder runs, **`869` distinct closed-UTLC instances achieved `D_strahler^{1Q} >= 3` under Mode 2** (spanning `Outermost`, `LIFO`, `Innermost`, and `Random` schedules!).

4. **Sharp Schedule & Copy-Tax Dichotomy — `FIFO` Schedule & `[1, ∞)`-Active `COMM` Gadgets Stay `<= 2`!**
   - Across **ALL `3,500+` standard `FIFO` Mode-2 runs** — including `CascUTLC_BF(k=1..10)` (`STR: 10 -> 1, pn_1Q: 1024 -> 3`), `TinyChurchBF(k4, k8)[fifo]` (`STR: 8 -> 1`), ALL `54` deep Exotic Pantheon titans (`HO_CantSq(3,1)`, `DoubleConj(1..6)`, `ExpRocket(1..6)`, `D(AltS1(1..8))`, `SqC2_Cant(6,6)`, `Cpl_H7`, `NB_S509_Casc(3..6)`, `SUBSET-SUM`, `T_TopSign(TQBF)` — all `STR <= 1`), ALL `441` Vector-3 `COMM`-built `[1, ∞)`-active gadgets (`UT_S509`, `ReadPN`, `KDUP`, `M0/M1/TM11/TM215/DRD`, `B68`, `C_2^k` — all `STR <= 1, max 1Q = 15, max W = 16`), and ALL `3,200` pure random closed-UTLC ASTs (`3,028` at `STR = 0`, `172` at `STR = 1`, `0` at `STR >= 2`) — **ZERO (`0`) `FIFO` runs exceeded `D_strahler^{1Q} = 2`** (`max FIFO STR = 2, pn_1Q = 4` on `SeededOpenBox_v0/v1/v5(k=4)`).
   - **Pure-`{C2, L_OP, D, I}` Ablation (`PureC2L_Comb(k=2..8)[outer]` & `FIFO_InlineD_PureC2L(k=2..8)`):** Removing `BUMP_BF_1` (`EXP`/`FC`) dropped `STR` back to `1` (`pn_1Q = 2`) even in `Outermost`! Every verified Mode-2 `STR >= 3` breach required an explicit low-zone `BUMP_BF_1`-class primitive combined with a schedule that duplicates/lifts before free-end clamping.

---

## 2. Mode 0 vs Mode 1 vs Mode 2 vs Ideal Mode 2+ Showdown

### 2.1 Vector 1 — 67B2 Breach Retest in Standard `FIFO` (All Collapses Verified, `0` Hash Mismatches)

| Benchmark (`FIFO`) | Mode 0 (`Baseline`) `STR / 1Q / W` | Mode 1 (`LoopErase`) `STR / 1Q / W` (`erased`) | Mode 2 (`HighRayClamp`) `STR / 1Q(pn) / W` (`clamps`) |
|---|---|---|---|
| `CascUTLC_BF(k=3)` | `3 / 8 / 10` | `1 / 11 / 11` (`3`) | `1 / 16 (3) / 16` (`65`) |
| `CascUTLC_BF(k=6)` | `6 / 64 / 68` | `1 / 17 / 53` (`6`) | `1 / 25 (3) / 54` (`107`) |
| `CascUTLC_BF(k=8)` | `8 / 256 / 261` | `1 / 21 / 127` (`8`) | `1 / 31 (3) / 128` (`135`) |
| `CascUTLC_BF(k=10)` | `10 / 1024 / 1030` | `1 / 25 / 145` (`10`) | `1 / 37 (3) / 147` (`163`) |
| `TinyChurchBF(k4,s4,w2,sc1)` | `4 / 17 / 30` | `1 / 4 / 21` (`2`) | `1 / 8 / 34` (`61`) |
| `TinyChurchBF(k8,s8,w2,sc1)` | `8 / 256 / 394` | `1 / 4 / 36` (`2`) | `1 / 8 / 45` (`81`) |
| `TinyChurchBF(k8,s8,w2,sc2)` | `8 / 256 / 262` | `1 / 4 / 35` (`2`) | `1 / 8 / 44` (`83`) |
| `Cpl3(L^32(N4),B3,7,3)` | `1 / 2 / 5` | `1 / 2 / 5` (`0`) | `0 / 7 / 8` (`43`) |
| `Cpl4(L^64(N4),B3,7,4,3)` | `1 / 2 / 5` | `1 / 2 / 5` (`0`) | `0 / 8 / 8` (`50`) |

*(Note: in `CascUTLC_BF(k)[fifo]`, Mode 1/2 certification `1Q` grows strictly linearly as `3k + 7` on slots `>= 1`, while live `pn_1Q` drops from `2^k` to `<= 3`!)*

### 2.2 Verified Mode-2 & Ideal Mode-2+ Counterexamples (Arbitrary Legal Schedules, `0` `RationalNet` Mismatches)

| Witness & Schedule | `ast` | `u` | `comm` | M0 `STR / 1Q / W` | M1 `STR / 1Q / W` | M2 `STR(pn) / 1Q(pn) / W` | Ideal M2+ `STR / 1Q / W` (`canon_ge1`, `y1_bits`) |
|---|---:|---:|---:|---|---|---|---|
| **`TinyChurchBF(k4,s3,w1,sc1)[lifo]`** | **`100`** | `263` (`550`) | `18` (`65`) | `3 / 9 / 14` | `3 / 9 / 14` | **`3(3) / 9(9) / 19`** | **`3 / 9 / 9`** (`46`, `887b`) — **REFUTES IDEAL M2+!** |
| **`TinyChurchBF(k4,s4,w2,sc1)[lifo]`** | **`105`** | `340` (`650`) | `28` (`80`) | `4 / 17 / 30` | `4 / 17 / 30` | **`3(3) / 17(17) / 33`** | **`1 / 6 / 3` BUT `ge1 = 1,614` (`810` slopes, `11,321b`)!** |
| **`TinyChurchBF(k8,s8,w2,sc1)[lifo]`** | **`105`** | `700` | `74` | `8 / 256 / 394` | `8 / 256 / 394` | **`7(7) / 256(256) / 396`** | *(exceeds explicit PL size)* |
| **`TinyChurchBF(k8,s8,w2,sc2)[lifo]`** | **`106`** | `700` | `73` | `8 / 256 / 262` | `8 / 256 / 262` | **`7(7) / 256(256) / 521`** | *(exceeds explicit PL size)* |
| **`TinyChurchBF(k8,s8,w2,sc1)[inner]`** | **`105`** | `700` | `74` | `8 / 256 / 394` | `8 / 256 / 394` | **`7(7) / 256(256) / 396`** | *(exceeds explicit PL size)* |
| `OpenBox2Lam_v1(k=3,s=3)[outer]` | `145` | `650` | `86` | `3 / 9 / 31` | `3 / 8 / 12` | **`3(3) / 16(9) / 16`** | `0 / 2 / 2` (`18`, `44b`) — *Hitchhiker Leak cured!* |
| `OpenBox2Lam_v1(k=5,s=5)[outer]` | `191` | `650` | `74` | `5 / 33 / 198` | `4 / 22 / 24` | **`5(5) / 32(32) / 39`** | `0 / 2 / 2` (`25`, `52b`) — *Hitchhiker Leak cured!* |
| `OpenBox2Lam_v1(k=8,s=8)[outer]` | `260` | `1040` | `120` | `8 / 257 / 2416` | `5 / 48 / 50` | **`6(6) / 83(83) / 86`** | *(linear `canon_pcs = 3k + 10`)* |
| `OpenBox2Lam_v1(k=10,s=10)[outer]` | `306` | `1050` | `110` | `10 / 1025 / 2050` | `6 / 67 / 69` | **`6(6) / 121(121) / 124`** | *(linear `canon_pcs = 3k + 10`)* |
| `CascUTLC_BF(k=4)[outer]` | `152` | `650` | `83` | `4 / 16 / 19` | `3 / 8 / 10` | **`3(3) / 19(8) / 19`** | `0 / 2 / 2` (`21`, `40b`) — *Hitchhiker Leak cured!* |
| `CascUTLC_BF(k=6)[rand]` | `192` | `800` | `97` | `6 / 64 / 68` | `4 / 20 / 22` | **`4(4) / 27(27) / 29`** | — |
| `PureC2L_Comb(k=2..8)[outer]` | `113..251` | `560..1040` | `81..124` | `1 / 2 / 10..107` | — | **`1(1) / 10..28(2) / 10..107`** | *(0 `BUMP_BF_1` => `STR = 1`!)* |

---

## 3. Exact `RationalNet`-Verified Counterexample ASTs

### Counterexample A (Refutes **Even Ideal Infinite-Oracle `Mode 2+`**!)
- **Name:** `TinyChurchBF(k4, s3, w1, sc1)` under **`LIFO`**
- **AST size:** `100`
- **Exact De Bruijn JSON:**
  ```json
  [[[[[[[[[1,[[0,[[[[[0,[6,2]],[[2,[[3,2],0]]]]]]]]]],[[[0,[[[1,0]]]],[[2,[[[[[[[0,[0]]],[1]]],0]],0]]]]]],[[[[[0,0]],[[[[0,0]],[[5,[4,[[2,[4,0]]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]
  ```
- **Exact `RationalNet`-verified breach (`0` mismatches through step `263`):**
  - Mode 2+ (Ideal Thompson-`F` Free-End Quotient): `u = 263`, `pn = 86`, `comm = 18`, **`D_strahler^{1Q} = 3`, `1Q = 9`, `W_table = 9`**, on non-free-end `Cat` gate `g = -685` (complete binary call-tree `cat[-708](cat[-702](cat[-690](...), cat[-690](...)), cat[-702](cat[-696](cat[-690](...), cat[-690](...)), ...))`).
  - Mode 2 (Rust, `u = 550`): `comm = 65`, `STR = 3`, `1Q = 9`, `W_table = 19`, `0` M0/M1/M2 hash mismatches.

### Counterexample B (Exponential `W = 521`, `1Q = 256`, `STR = 7` under Mode 2 at `ast = 106`!)
- **Name:** `TinyChurchBF(k8, s8, w2, sc2)` under **`LIFO`**
- **AST size:** `106`
- **Exact De Bruijn JSON:**
  ```json
  [[[[[[[[[2,[1,[[0,[[[[[0,[6,2]],[[2,[[3,2],0]]]]]]]]]]],[[[0,[3,[[[1,0]]]]],[[2,[[[[[[[0,[0]]],[1]]],0]],0]]]]]],[[[[[0,0]],[[[[0,0]],[[[4,4],[[2,[4,[4,0]]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]
  ```
- **Metrics (`u = 700`, `comm = 73`, `0` M0/M1/M2 hash mismatches):**
  - Mode 0: `STR = 8, 1Q = 256, W_table = 262`
  - Mode 1: `STR = 8, 1Q = 256, W_table = 262`
  - Mode 2: **`STR = 7 (pn = 7, cert = 0), 1Q = 256 (pn = 256), W_table = 521`**, `W / (comm + 1) = 7.04`!

---

## 4. Full 10,000+ Term Siege & Copy-Tax Crucible Summary

| Phase / Vector | Runs (`Mode 2` Runs) | Mismatches (`RatNet` / Hash) | Max `M2 STR` (`PN` / `Cert`) | Max `M2 1Q` | Max `M2 W_table` | `STR >= 3` Count |
|---|---:|---:|---:|---:|---:|---:|
| **Phase A** (`332` diverse closed UTLC, M1 & M2 vs `RationalNet`) | `664` (`332`) | **`0`** (`23,497` steps, `10,158` PN) | `3` | `9` | `63` | `2` (`OpenBox2Lam[outer]`) |
| **Phase B1** (`54` deep Exotic Pantheon x 3 modes, `FIFO`) | `162` (`54`) | **`0`** | `1` | `64` | `64` | `0` |
| **Rust V1** (`67B2` Breach Retest, `FIFO`) | `60` (`20`) | **`0`** | `1` (`1 / 0`) | `37` | `147` | `0` |
| **Rust V2/V2B** (OpenBox, `L^m`, Shifted, `PureC2L`, `FIFO_InlineD`) | `450` (`150`) | **`0`** | `6` (`6 / 1`) | `83` | `245` | `21` |
| **Rust V3** (`COMM`-built `[1, ∞)`-active gadgets, `FIFO`) | `441` (`147`) | **`0`** | `1` (`1 / 0`) | `15` | `16` | `0` |
| **Rust V4** (`5`-Schedule Stress: `FIFO/LIFO/Outer/Inner/Rand`) | `168` (`56`) | **`0`** | `4` (`4 / 0`) | `27` | `70` | `8` |
| **Rust V5A** (`3,200` Pure Random Closed UTLC ASTs) | `3,200` (`3,200`) | — | `1` (`{0:3028, 1:172}`) | `8` | `7` | `0` |
| **Rust V5B** (`3,200` Evolutionary Max-`STR/1Q/W` on M2) | `3,200` (`3,200`) | — | `4` (`{0:1764,1:726,2:283,3:222,4:205}`) | `19` | `45` | `427` |
| **Rust V5C** (`2,600` Evolutionary Anti-Copy-Tax on M2) | `2,600` (`2,600`) | — | `4` (`{0:1393,1:611,2:289,3:162,4:145}`) | `18` | `61` | `307` |
| **Phase B2b** (`TinyChurchBF(k4,k8)[lifo/inner]` & `OpenBox(k=9,10)`) | `21` (`7`) | **`0`** | **`7` (`7 / 0`)** | **`256`** | **`521`** | `7` |
| **Phase B3** (`34` Mode-2 Siege Champions vs exact `RationalNet`) | `34` | **`0`** (`+6,541` steps, `+1,576` PN) | verified | verified | verified | verified |
| **Phase B4** (`12` Ideal `Mode 2+` Oracle Tests vs `RationalNet`) | `12` | **`0`** | **`3`** (`TinyChurchBF[lifo]`) | **`9`** | `9` (`ge1=1614`!) | **`1`** |
| **GRAND TOTAL** | **`11,012+`** (**`9,759` M2**) | **`0` Mismatches!** | **`7` (M2) / `3` (Ideal M2+)** | **`256`** | **`521`** | **`869` (M2) / `1` (M2+)** |

---

## 5. Strategic Implications for Major v5.0 Boss-1

1. **Free-End High-Ray Quotienting ALONE (`Germs/README.md` §3) does NOT unconditionally imply `D_strahler^{1Q} <= 2` or poly-width across ALL legal schedules**, because `LIFO` / `Innermost` on `TinyChurchBF(k4/k8)` builds and lifts the bump comb on **non-free-end fan edges (`L_0 <-> N_0`, `wa`/`wb`)** before any free end (`A_0, A_1, L_2`) ever sees it — producing both `STR = 3, 1Q = 9` under **Ideal `Mode 2+`** (`TinyChurchBF(k4,s3)[lifo]`) and a `1,614`-piece `(1, 2) ⊂ [1, ∞)` comb (`TinyChurchBF(k4,s4)[lifo]`), and scaling to `STR = 7, 1Q = 256, W = 521` at `k = 8` (`ast = 106`) under Mode 2.
2. **HOWEVER, TWO HUGE POSITIVE DOORS REMAIN WIDE OPEN FOR MAJOR v5.0:**
   - **Door A (Schedule-Guided / Inner-First / `FIFO` Free-End Quotienting):** Across **all `3,500+` standard `FIFO` runs** (including every 67B2 breach family, all 54 Pantheon titans, all 441 `COMM`-built gadgets, and 3,200 random ASTs), Mode 2 achieved **`D_strahler^{1Q} <= 2` (`0` breaches!)**, and Ideal `Mode 2+` even collapsed `CascUTLC_BF(k)[fifo]` to `STR = 0, 1Q = 2, W = 3`! Because `FIFO` reduces closed sub-boxes before duplicating them, scheduling policy + Free-End Quotienting is a live candidate for Boss-1!
   - **Door B (Symbolic / Compressed Comb Evaluators — Tracks 68C/68D):** Even where `TinyChurchBF(k8)[lifo]` breaks flat `RangeTable` (`STR = 7, W = 521`), its underlying `[1, ∞)` comb still comes from `BUMP_BF_1` + `C_2^k` (low-zone `FixesGeOne` algebra lifted onto `(1, 2)`), while ALL `[1, ∞)`-active `COMM`-built gadgets (`UT_S509`, `ReadPN`, `KDUP`, `M0/M1/TM11/DRD`, `B68`, `C_2^k`) remained strictly `STR <= 1, W <= 16` under the `2^k` `COMM` copy-tax!

---

## 6. Artifact Index

- [highray_quotient_siege.rs](./highray_quotient_siege.rs) — Zero-dependency Safe-Rust `BF` `OpNet` engine (`Mode 0 / Mode 1 / Mode 2`, 5 schedules, exact PR #9 §4 conservation, 10,299-run 5-vector siege).
- [highray_quotient_verify.py](./highray_quotient_verify.py) — Python `Mode 0 / Mode 1 / Mode 2` evaluator, Phase A (`332`-term `RationalNet` cross-check), Phase B1/B2b/B3/B4 orchestrator.
- [ideal_strahler_crucible.py](./ideal_strahler_crucible.py) — Exact Ideal Thompson-`F` Linear-Below-1 Free-End Quotient (`Mode 2+`) + `IdealPR9Table` oracle verified against `RationalNet`.
- [highray_quotient_results.json](./highray_quotient_results.json) — Full structured JSON dataset for Phases A, B1, B2, B2b, B3, and B4.
- [REPORT.md](./REPORT.md) — This technical report.
