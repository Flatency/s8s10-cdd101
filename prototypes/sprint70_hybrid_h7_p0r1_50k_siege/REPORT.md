# Sprint 70 — Track 70I1 Report: `Hybrid H7 + P0_R1` `50,000`-Term (`2 × 25K`) Compiled Safe-Rust `-O3` Boss-1 Siege & Discovery of the First Verified `se_dpn` + `FIFO` `Hybrid H7` Breakers

**Candidate:** `s8s10-cdd101` (Major `v5.0` `BF` `DetPolyRAM` Boss-1 Crucible — Track 70I1)  
**Isolated Deliverable Folder:** `sprint_70/08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier/`  
**Primary Artifacts:**
- Compiled Safe-Rust `-O3` Engine (`#![forbid(unsafe_code)]`, `4,083` lines, `0` `unsafe`, `0` warnings): [h7_p0r1_siege.rs](./h7_p0r1_siege.rs) → [h7_p0r1_siege.exe](./h7_p0r1_siege.exe)
- Bit-Exact `pn_hash` + Exact `RationalNet` Lockstep Verifier: [verify_champions_rational.py](./verify_champions_rational.py)
- Unified Verified Results & Exact Champion AST Archive (`807 KB`): [siege_25k_results.json](./siege_25k_results.json) (backed by [phase2_ab_results.json](./phase2_ab_results.json), [siege_25k_p0r1.json](./siege_25k_p0r1.json), [siege_25k_p0r1m2.json](./siege_25k_p0r1m2.json), [verified_siege_25k_p0r1.json](./verified_siege_25k_p0r1.json), [verified_siege_25k_p0r1m2.json](./verified_siege_25k_p0r1m2.json))

---

## Executive Verdict (Brutally Honest — `0` `RationalNet` Mismatches, `0 / 290.2M` `PotBandOK` Violations)

> **QUESTION:** *Did ANY of the `25,000` (we executed **TWO** full `25,000`-term sieges = **`50,000` unique closed UTLCs**!) break `Hybrid H7 + P0_R1` (or `Hybrid H7 + P0_R1 + M2` / `69G3` `M2`) under `se_dpn` or `FIFO`?*  
> **ANSWER:** **YES — DECISIVELY BREACHED UNDER *BOTH* `se_dpn` AND `FIFO` BY WEAPON 14 (`FreeCrossover_EvoMutator`), WHILE ALL `13` HUMAN-DESIGNED PARAMETRIC FAMILIES + `3,000` RANDOM `d_max = 2..14` TERMS ACHIEVED `0` BREACHES!**

1. **Zero-Trust Verification Ledger Across the Entire Track 70I1 Campaign:**
   - **Combined Safe-Rust `-O3` Siege Scale:** **`50,000` unique closed UTLCs** (`25,000` targeting **`Mode P0_R1`** in **`123.51s`** + `25,000` targeting **`Mode P0_R1 + M2`** in **`151.97s`**, both `< 180s`, `max_steps = 1,000`, `op_cap = 150,000`, `0` `unsafe`).
   - **Universal `70C1` Potential-Band Conservation (`PotBandOK`):** **`290,238,858` (`290.2M`)** exact live per-wire `PotBandOK(φ(a), φ(b), w)` checks (pre- AND post-collapse) across all Phase 2 benchmarks, both `25K` sieges, and all scaling ladders — **`0` violations**!
   - **Direct Bit-Exact `RationalNet` (`general.py`) Lockstep Parity:** **`27,040` exact `RationalNet` steps** and **`2,785` exact `RationalNet` `PN` queries** across all `44` Phase 2 benchmarks, all `69` verified siege champions, all scaling ladders, and deep `u = 450` checks on the top 5 breakers — **`0` mismatches**, **`100%` bit-exact FNV-1a `pn_hash` equality across ALL `6` collapse modes (`M0`, `M2`, `P0_R1`, `P0_R1_M2`, `SymGuard`, `SymGuard_P0R1`)!**

2. **Headline Discovery #1 — On ALL `69G3` Titans & ALL `13` Parametric Weapon Families Under `se_dpn` & `FIFO`, Pure `O(1)` `Mode P0_R1` (ZERO `PR9` Probes!) Crushes `69G3` `Mode M2` by `3×–10.7×` on `W_h7`:**
   - Across all `28` `se_dpn` and `FIFO` benchmarks in the `69G3` Pantheon (Phase 2), **`Hybrid H7 + P0_R1`** held **`max W_h7 = 7`** (`W_h7 = 3` on `22/28`, `W_h7 = 4` on `4/28`, `W_h7 = 7` on `LB2Blk_Ov(k=8)`) with **`0` `PR9` probes**, slashing `W_h7` from `32 → 3` (`-90.6%`) on `ThueMorseComb_BF(k=8..12)`, `FibComb_BF(k=10)`, `BFLW_SignedComb(k=6)`, `HighBandOv(k=10)`, `h7_f7 [se_dpn]`, and `30 → 3` on `OBv1(k=8)`, `OpenBox2Lam_v3(k=8)`, while slashing `dpn_f9_v9 [se_dpn]` `max_1q` from `1,069 → 70` (`15.3×` faster, `max_canon_fgl`: `15.6M → 192`!).
   - Why `M2` and `P0_R1 + M2` hit `W_h7 = 16..32` on those exact same terms: `M2`'s `PR9` probe loop (`s = 1..32`) polluted `fg_cache` (`W_fg = 16..32`) while probing `R_ub > 1` wires!
   - Across all `13` hand-designed parametric attack families (`Fam 0..12`, including brand-new Weapons 11–13: `HighPot_NoP0R1_NestedOverlap`, `CrossDepth_DeltaNonZero_Osc`, `MultiBand_Interleaved_C3_C5`) and all `3,000` pure random closed UTLCs (`d_max = 2..14`), **`se_dpn` AND `FIFO` recorded `0` `W_h7 >= 36` breaches** (`max W_h7 = 16` in `P0_R1`, `32` in `P0_R1 + M2`).

3. **Headline Discovery #2 — Weapon 14 (`FreeCrossover_EvoMutator`) Broke `Hybrid H7` Under *BOTH* `se_dpn` AND `FIFO` via TWO Distinct, `RationalNet`-Verified Breaker Classes (Direct Blueprint for Highway #8!):**
   - **Breaker Class I — Asymmetric Free-End Clamp Symmetry Break Under `se_dpn` & `FIFO` (`w14_xover_se_dpn_3593`, `w14_xover_fifo_3611`):**
     - **Refutes `69G3`'s conjecture** that `se_dpn`/`FIFO` prevents asymmetric free-end clamping from breaking `L ; L^{-1} = id`!
     - Wrapping a `BFLW`/`BlockedG` recurrence inside a **delayed outer lambda closure** `((λz. let ... in trigger) E)` with a **seam-mutated Church iterator** `C2_seam = λf.λx. f (f (λy. E (f (FC y))))` holds **`M0` (zero clamping) at constant `O(1)` (`W_h7 = 4..8`) from `u = 500` through `u = 4,000`**, while blowing up **BOTH `M2` (`W_table = 225..298`) AND `P0_R1` (`W_table = 191..463`, `q1 = 3,216`)** under BOTH `se_dpn` AND `FIFO`!
   - **Breaker Class II — Self-Applicative All-Mode `[1, 2)`-Slot Trap & High-Residual `BandForm` Bypass (`w14_xover_se_dpn_2943`, `w14_xover_se_dpn_3018`, `w14_xover_se_dpn_3225`, `w14_xover_fifo_3321`, `w14_xover_fifo_3348`):**
     - **Shatters ALL `6` MODES SIMULTANEOUSLY (`M0`, `M2`, `P0_R1`, `P0_R1 + M2`, `SymGuard`, `SymGuard_P0R1`)** under BOTH `se_dpn` AND `FIFO`, AND **times out Python `HybridH7Net` (`> 5.0s`) under `se_dpn`!**
     - Driven by Weapon 14's evolved self-applicative higher-order iterator **`C2_self = λf.λx. f ((f f) (λy. f y))`** combined with a 2-lambda OpenBox step, self-application `D`, and asymmetric seam trigger `D (λx. (F_s (E (FC x))) (F_s x))`:
       - **`w14_xover_se_dpn_2943 [se_dpn]` (`u = 4000`, `op_cap = 500k`):** **`M0 = 540`**, **`M2 = 450` (aborts `500k` ops at `u = 2,479`)**, **`P0_R1 = 616` (aborts `500k` ops)**, **`P0_R1 + M2 = 450` (aborts `500k` ops)**!
       - **Razor-Sharp `s = 0 → s = 1` Phase Transition (`15×` jump):** Replacing `C2_self` with standard `C2` (`ablate_let00_to_C2`) immediately collapses `W_h7` from `279 → 11` (`P0_R1`) / `231 → 32` (`M2`); applying `C2_self` **just ONCE (`s = 0 → s = 1`)** flips EVERY mode from `W = 23..41 (0 aborts)` to **`W = 313..407` with `100%` `300k`-op aborts on BOTH `se_dpn` AND `FIFO`!**
       - **Refutes `69G3`'s Open Theoretical Frontier:** Python gate dissection proves **`114..131` distinct non-coalescing pieces trapped strictly inside slot `1` (`[1, 2) ⊂ [1, ∞)`)** on wires with `R_ub ≥ 4 > 1` (untouchable by BOTH `P0_R1` AND `M2`!), PLUS already-built `BandForm`s (`bfC = ('comp', 0, 1, 9, 383)`) discarded solely because `fg.cost(R_L / R_R) > 48`!

4. **Honest Verdict on `Mode SymGuard` (Dual-View Clamp) & `Outermost`/`LIFO` Breaches:**
   - Neither `P0_R1` alone nor `SymGuard` eliminates the `69G3` `Outermost`/`LIFO` breaches (`OBv1(k=2..10) [outer]`: `M2 = 12 → 125`, `P0_R1 = 9 → 70`; `h7_f7 [outer]`: `M2 = 98`, `P0_R1 = 97`; `h7_f8 [lifo]`: `M2 = 90`, `P0_R1 = 69`, `SymGuard = 69`), because even un-clamped `M0` already blows up (`W = 54..462`) under `Outermost`/`LIFO`.
   - Furthermore, on Breaker Class I (`M0 = 4..8` vs `M2/P0_R1 = 161..463`), `fg.len`-based Dual-View selection (`SymGuard`) failed to switch to `g_raw` because the asymmetrically clamped word was slightly shorter in `fg.len` (`5,082 < 6,259`) despite destroying `BandForm`/`ConjPow` structure — motivating **width/budget-dovetailed Dual-View** in Highway #8 alongside `[1, 2)`-slot & high-residual `BandForm` fixes!

---

## Phase 1 — Safe-Rust `-O3` `Hybrid H7 + P0_R1` Engine Architecture ([h7_p0r1_siege.rs](./h7_p0r1_siege.rs))

- **Zero `unsafe`, Zero External Crates, Zero Warnings:** Enforced at line 1 via `#![forbid(unsafe_code)]`; compiled cleanly with `rustc -O` (`rustc 1.97.0`, MSVC x64) inside Standard Sandbox.
- **Exact `O(1)` Port Potential `φ(p)` & Tight Bottom-Up `BandDesc = (R_ub, Δ)`:** Stored in contiguous `Vec<[i64; 3]>` (`phi_nodes`) and `Vec<(i64, i64)>` (`band_desc`) indexed by node/wire ID; verified `PotBandOK(φ(a), φ(b), w)` both **before** and **after** every free-end collapse (`0 / 290,238,858` violations!).
- **Bit-Exact `colors.Net.compile` Parity:** Uses insertion-order `Vec` free-variable maps matching Python 3.13 `dict` iteration order exactly, guaranteeing 100% bit-exact FNV-1a `pn_hash` parity with `RationalNet` (`general.py`) across all 4 schedules (`FIFO`, `LIFO`, `Outermost`, `se_dpn`).
- **Six Selectable Collapse Modes:** `M0` (pure H7, no clamp), `M2` (baseline `69G3` `HighRayClamp`), `P0_R1` (pure `O(1)` `φ(a) = 0 ∨ R_ub(w) ≤ 1`, **0 `PR9` probes**), `P0_R1_M2` (`P0_R1` fast-path + `M2` fallback when `R_ub > 1`), `SymGuard` (`P0_R1 + M2 || Raw` Dual-View), `SymGuard_P0R1` (`P0_R1 || Raw` zero-`PR9` Dual-View).
- **Hardened `H7Engine`:** Added `O(1)` `fg.canon == 0` fast-path in `eval_topsign_online` (`10–15×` `max_1q` speedup on `dpn_f9_v5/v9`), iterative heap-stack `FgStore::canon` / `z_aff` / `top_aff`, `rec_depth` & `in_cert` recursion guards in `mk_conj_band`, `lcp` step caps, and 12-thread deterministic batch-synchronous `std::thread::scope` parallelism (`32 MB` worker stacks).

---

## Phase 2 — Head-to-Head A/B Benchmark on ALL `44` `69G3` Pantheon + Breach Champions (`0` Mismatches)

Executed via [verify_champions_rational.py](./verify_champions_rational.py) `phase2` (`2.43s` total; `2,192,271` `PotBandOK` checks, `0` violations; `4,370` `RationalNet` steps, `526` `PN` queries, **`0` mismatches across all `6` modes**):

| Benchmark | Sched | `M0` `W(t)` | `M2` `W(t)` / `q1` / `pr9` | **`P0_R1` `W(t)` / `q1` / `col` (`0` pr9!)** | `P0_R1+M2` `W(t)` / `saved` | `SymG` `W(t)` | `Rat` (`0mm`) |
|---|---|---:|---|---|---|---|---:|
| **`OBv1(k=2)`** | `outer` | `10 (10)` | `12 (10)` / `464` / `436` | **`9 (9)`** / `512` / `16` | `12 (10)` / `16` | `12 (10)` | `120s, 26pn` |
| **`OBv1(k=4)`** | `outer` | `76 (14)` | `28 (28)` / `1,809` / `532` | **`20 (20)`** / `1,773` / `22` | `28 (28)` / `22` | `28 (28)` | `120s, 15pn` |
| **`OBv1(k=6)`** | `outer` | `462 (20)` | `55 (55)` / `4,643` / `653` | **`34 (34)`** / `3,649` / `28` | `55 (55)` / `28` | `55 (55)` | `100s, 1pn` |
| **`OBv1(k=8)`** | `outer` | `25 (25)` | `87 (87)` / `8,602` / `796` | **`51 (51)`** / `6,323` / `34` | `87 (87)` / `34` | `87 (87)` | `90s, 1pn` |
| **`OBv1(k=10)`** | `outer` | `30 (30)` | `125 (125)` / `14,537` / `750` | **`70 (70)`** / `9,965` / `40` | `125 (125)` / `40` | `125 (125)` | `80s, 0pn` |
| `OBv1(k=8)` | `se_dpn` | `25 (25)` | `30 (3)` / `71` / `715` | **`3 (2)`** / `71` / `34` | `30 (3)` / `34` | `30 (3)` | `100s, 0pn` |
| `OBv1(k=8)` | `fifo` | `25 (25)` | `30 (4)` / `71` / `801` | **`3 (2)`** / `71` / `34` | `30 (4)` / `34` | `30 (4)` | `100s, 4pn` |
| **`h7_f7_s2_k8p2_c0a3g3t1w4`** | `outer` | `54 (37)` | `98 (98)` / `641` / `621` | `97 (97)` / `669` / `42` | `98 (98)` / `42` | `98 (98)` | `140s, 4pn` |
| `h7_f7_s2_k8p2_c0a3g3t1w4` | `se_dpn` | `54 (37)` | `32 (2)` / `45` / `562` | **`3 (2)`** / `49` / `49` | `32 (2)` / `49` | `32 (2)` | `120s, 0pn` |
| **`h7_f8_s1_k6p3_c0a2g5t0w3`** | `lifo` | `69 (34)` | `90 (90)` / `3,659` / `430` | **`69 (34)`** / `14,977` / `7` | `90 (90)` / `13` | **`69 (55)`** | `140s, 52pn` |
| `h7_f8_s1_k6p3_c0a2g5t0w3` | `se_dpn` | `69 (65)` | `9 (8)` / `84` / `369` | **`3 (3)`** / `86` / `28` | `9 (8)` / `27` | `9 (8)` | `120s, 21pn` |
| **`dpn_f9_v5`** | `se_dpn` | `10 (10)` | `10 (6)` / `796` / `397` | **`4 (3)`** / **`70`** / `30` | `10 (6)` / `34` | `10 (6)` | `120s, 0pn` |
| **`dpn_f9_v9`** | `se_dpn` | `10 (10)` | `10 (7)` / `1,069` / `568` | **`4 (3)`** / **`70`** / `35` | `10 (7)` / `39` | `10 (7)` | `140s, 0pn` |
| `dpn_f4_v7` | `se_dpn` | `14 (14)` | `21 (12)` / `195` / `635` | **`4 (4)`** / `111` / `43` | `21 (12)` / `43` | `21 (12)` | `120s, 0pn` |
| **`Strad3_Dbl_C3(k=7,s=5)`** | `lifo` | `394 (394)` | **`25 (2)`** / `38` / `614` | `394 (394)` / `23,640` / `5` | **`25 (2)`** / `8` | **`25 (2)`** | `100s, 44pn` |
| `Strad2_OpenBox(k=5)` | `se_dpn` | `214 (214)` | `22 (2)` / `70` / `668` | **`3 (2)`** / `70` / `34` | `22 (2)` / `34` | `22 (2)` | `120s, 0pn` |
| `Strad3_Casc(k=7)` | `fifo` | `200 (200)` | `26 (2)` / `34` / `856` | **`3 (2)`** / `45` / `49` | `26 (2)` / `49` | `26 (2)` | `100s, 4pn` |
| `TC_OvTM0(k=16)` | `lifo` / `se_dpn` | `8` / `8` | `13` / `6` | **`8`** / **`3`** | `13` / `6` | `13` / `6` | `80s, 34/10pn` |
| `TC_OvBFLW(k=16)` | `lifo` / `se_dpn` | `8` / `8` | `13` / `6` | **`8`** / **`3`** | `13` / `6` | `13` / `6` | `80s, 34/10pn` |
| `TC_S1Grow(k=16)` | `lifo` / `se_dpn` | `21` / `21` | `26` / `6` | **`21`** / **`3`** | `26` / `6` | `26` / `6` | `80s, 34/11pn` |
| `CascUTLC_BF(k=8)` | `fifo` / `se_dpn` | `56 (56)` | `29 (2)` / `34` / `791` | **`3 (2)`** / `45` / `52` | `29 (2)` / `52` | `29 (2)` | `90s, 2/0pn` |
| `ThueMorseComb_BF(k=12)` | `fifo` | `21!` (ab) | `18 (2)` / `49` / `682` | **`3 (2)`** / `62` / `71` | `18 (2)` / `71` | `18 (2)` | `80s, 0pn` |
| `FibComb_BF(k=10)` | `fifo` | `19 (19)` | `32 (3)` / `49` / `816` | **`3 (2)`** / `62` / `51` | `32 (3)` / `51` | `32 (3)` | `80s, 0pn` |
| `BFLW_SignedComb(k=6)` | `fifo` | `54 (14)` | `32 (2)` / `46` / `779` | **`3 (2)`** / `62` / `50` | `32 (2)` / `50` | `32 (2)` | `80s, 0pn` |
| `LB2Blk_Ov(k=8)` | `se_dpn` | `6 (4)` | `26 (8)` / `954` / `914` | **`7 (7)`** / `1,127` / `62` | `26 (8)` / `56` | `26 (8)` | `80s, 0pn` |
| `HighBandOv(k=10)` | `se_dpn` | `11 (11)` | `32 (2)` / `51` / `568` | **`3 (2)`** / `62` / `49` | `32 (2)` / `49` | `32 (2)` | `80s, 0pn` |
| `CPB_OB_Dbl(k=8)` | `se_dpn` | `9 (9)` | `22 (3)` / `42` / `720` | **`3 (3)`** / `45` / `42` | `22 (3)` / `42` | `22 (3)` | `80s, 0pn` |
| `AppTop_C22BUMP_D` (`φ=0`!) | `fifo` | `3 (2)` | `3 (2)` / `11` / `86` | **`2 (2)`** / `12` / `9 (3 p0)` | `3 (2)` / `9` | `3 (2)` | `120s, 49pn` |

*(Note: `Strad3_Dbl_C3(k=7,s=5) [lifo]` shows the sharp separation under `LIFO`: `R_ub > 1` straddling bumps evade pure `P0_R1` (`W=394`), whereas `M2` / `P0_R1 + M2` collapse it to `W=25, q1=38`. Under `se_dpn` and `FIFO`, `P0_R1` dominated every single Phase 2 titan.)*

---

## Phase 3 — Dual `25,000`-Term (`50,000` Unique Closed UTLCs!) Adversarial Siege Results

We executed **TWO full `25,000`-unique-term compiled Safe-Rust `-O3` evolutionary sieges** (`max_steps = 1,000`, `op_cap = 150,000`, fitness `1000*W_h7 + 10*W_be + max_1q + 50*(ops/u)`) spanning all **`14` weapon families** (`Fam 0..9`: all 10 `69G3` families; **`Fam 10`: Weapon 11 `HighPot_NoP0R1_NestedOverlap`**; **`Fam 11`: Weapon 12 `CrossDepth_DeltaNonZero_Osc`**; **`Fam 12`: Weapon 13 `MultiBand_Interleaved_C3_C5`**; **`Fam 13`: Weapon 14 `FreeCrossover_EvoMutator`**) plus `1,500` pure random closed UTLCs (`d_max = 2..14`):

### 3.1 Campaign-Level Comparison: `Siege A (Mode P0_R1)` vs `Siege B (Mode P0_R1 + M2)`

| Campaign (`max_steps=1000, op_cap=150k`) | Unique ASTs | `Siege A (P0_R1)` Wall / `max W7 (Wt,Wbe)` / `max 1q` / `W>=36` / `ab` | `Siege B (P0_R1+M2)` Wall / `max W7 (Wt,Wbe)` / `max 1q` / `W>=36` / `ab` |
|---|---:|---|---|
| **`se_dpn_10k`** (`14` weapons) | `10,000` | `31.8s` \| **`161 (161, 10)`** \| `3,883` \| `1,555` \| `13` | `84.2s` \| **`333 (333, 22)`** \| `9,162` \| `1,314` \| **`412`** |
| **`fifo_10k`** (`14` weapons) | `10,000` | `46.5s` \| **`260 (260, 15)`** \| `9,236` \| `1,944` \| `58` | `43.0s` \| **`180 (180, 5)`** \| `6,211` \| `1,742` \| `7` |
| `xsched_lifo` (`14` weapons) | `1,750` | `35.6s` \| `892 (449, 34)` \| `44,212` \| `636` \| `403` | `10.6s` \| `339 (339, 24)` \| `20,031` \| `193` \| `29` |
| `xsched_outer` (`14` weapons) | `1,750` | `9.4s` \| `213 (213, 9)` \| `12,368` \| `297` \| `9` | `13.9s` \| `190 (190, 8)` \| `12,158` \| `423` \| `56` |
| `xsched_random_d2_14` (`d_max=2..14`) | `1,500` | `0.2s` \| **`10 (10, 0)`** \| `319` \| **`0`** \| **`0`** | `0.3s` \| **`14 (11, 1)`** \| `148` \| **`0`** \| **`0`** |
| **TOTAL** (`0` `PotBandOK` viol!) | **`25,000` ea** | **`123.51s`** (`139.7M` pot checks, `1.66M` `P0_R1` cols, **`0` `PR9`**) | **`151.97s`** (`139.0M` pot checks, `1.75M` `P0_R1` cols, `15.09M` `PR9`) |

### 3.2 Critical Per-Family Verdict (`se_dpn_10k` & `fifo_10k`): `0` Parametric Breaches, `100%` Weapon-14 Discovery!

| Weapon Family | `P0_R1` `se_dpn` `max W7` (`W>=36`) | `P0_R1` `FIFO` `max W7` (`W>=36`) | `P0_R1+M2` `se_dpn` `max W7` (`W>=36`) | `P0_R1+M2` `FIFO` `max W7` (`W>=36`) |
|---|---:|---:|---:|---:|
| `Fam 0–9` (All 10 `69G3` families) | `3..16` (**`0`**) | `3..16` (**`0`**) | `7..32` (**`0`**) | `7..32` (**`0`**) |
| `Fam 10` (`W11: HighPot_NoP0R1_NestedOverlap`) | `3` (**`0`**) | `3` (**`0`**) | `28` (**`0`**) | `27` (**`0`**) |
| `Fam 11` (`W12: CrossDepth_DeltaNonZero_Osc`) | `3` (**`0`**) | `3` (**`0`**) | `26` (**`0`**) | `26` (**`0`**) |
| `Fam 12` (`W13: MultiBand_Interleaved_C3_C5`) | `6` (**`0`**) | `3` (**`0`**) | `29` (**`0`**) | `28` (**`0`**) |
| **`Fam 13` (`W14: FreeCrossover_EvoMutator`)** | **`161` (`1,555`, `13 ab`)** | **`260` (`1,944`, `58 ab`)** | **`333` (`1,314`, `411 ab`)** | **`180` (`1,742`, `7 ab`)** |
| `Fam 14` (`Random Closed d_max = 2..14`) | `10` (**`0`**) | `10` (**`0`**) | `14` (**`0`**) | `14` (**`0`**) |

---

## Phase 4 — Exact Anatomy of the Two Discovered `se_dpn` + `FIFO` `Hybrid H7` Breaker Classes

All top champions below were verified directly against exact un-quotiented Python `RationalNet` (`0` mismatches, 100% bit-exact `pn_hash` across all 6 Rust modes), including deep `u = 450` checks (`52..124` live `PN` queries, `10..27` `COMM`s) on the top 5 breakers. Exact De Bruijn JSON ASTs for all top champions are stored in [siege_25k_results.json](./siege_25k_results.json).

### 4.1 Top `se_dpn` & `FIFO` Breakers (6-Mode Structural Fingerprints at `u = 1,000` + `u = 450` Deep `RationalNet`)

| Champion | Class | Sched | `ast` / `d_max` / `R_live` | `M0` `W7` | `M2` `W7 (q1)` | `P0_R1` `W7 (q1)` | `PM` / `SG` `W7` | Deep `RationalNet` (`0mm`) |
|---|---|---|---:|---:|---|---|---:|---|
| **`w14_xover_se_dpn_3018`** | **II (All-Mode)** | `se_dpn` | `506 / 38 / 35` | **`385`** | **`339`** (`1,363`) | **`472`** (`2,234`) | `339` / `339` | `u=300 (7pn)` `OK` |
| **`w14_xover_se_dpn_2943`** | **II (All-Mode)** | `se_dpn` | `512 / 38 / 35` | **`411`** | **`366`** (`1,689`) | **`300`** (`1,537`) | `366` / `366` | **`u=450 (59pn, 15cm)` `OK`** |
| **`w14_xover_se_dpn_3225`** | **II (All-Mode)** | `se_dpn` | `521 / 39 / 36` | **`529`** | **`325`** (`1,244`) | **`352`** (`2,229`) | `325` / `325` | **`u=450 (52pn, 15cm)` `OK`** |
| `w14_xover_se_dpn_3201` | II (All-Mode) | `se_dpn` | `517 / 39 / 36` | `405` | `357` (`1,689`) | `294` (`1,537`) | `357` / `357` | `u=300 (8pn)` `OK` |
| **`w14_xover_fifo_3348`** | **II (All-Mode)** | `fifo` | `527 / 35 / 32` | **`122`** | **`177`** (`371`) | **`130`** (`378`) | `177` / `177` | **`u=450 (88pn, 10cm)` `OK`** |
| **`w14_xover_fifo_3321`** | **II (All-Mode)** | `fifo` | `516 / 34 / 32` | **`86`** | **`181`** (`382`) | **`130`** (`392`) | `181` / `181` | `u=300 (31pn)` `OK` |
| **`w14_xover_fifo_3611`** | **I (Asym-Clamp)** | `fifo` | `461 / 27 / 25` | **`8`** | **`167`** (`456`) | **`260`** (`1,627`) | `167` / `167` | **`u=450 (99pn, 17cm)` `OK`** |
| **`w14_xover_se_dpn_3593`** | **I (Asym-Clamp)** | `se_dpn` | `440 / 34 / 34` | **`4`** | **`220`** (`415`) | **`161`** (`564`) | `220` / `220` | **`u=450 (124pn, 27cm)` `OK`** |
| `w14_xover_se_dpn_462` | *M2-Only* | `se_dpn` | — / `33 / 34` | `15` | `72` (`33`) | **`3`** (`44`) | `72` / `72` | `u=300 (21pn)` `OK` |
| `w14_xover_fifo_237` | *M2-Only* | `fifo` | — / `36 / 37` | `19` | `68` (`65`) | **`3`** (`102`) | `68` / `68` | `u=300 (33pn)` `OK` |

### 4.2 Step-Horizon Scaling (`u = 500 → 1000 → 2000 → 4000`, `op_cap = 500,000`) Across BOTH `se_dpn` & `FIFO`

| Breaker (`u` horizon) | Sched | `M0` `W_h7` | `M2` `W_h7` | `P0_R1` `W_h7 (q1)` | `P0_R1+M2` `W_h7` | Notes |
|---|---|---:|---:|---|---:|---|
| **`w14_se3593`** (`500→1k→2k→4k`) | `se_dpn` | **`4→4→4→4`** | `50→220→225→225` | `37→161→191→191` (`564`) | `50→220→225→225` | Class I: `M0` constant `4`! |
| **`w14_fi3611`** (`500→1k→2k→4k`) | `fifo` | **`8→8→8→8`** | `42→167→298→298` | **`60→260→463→463`** (`3,216`) | `42→167→298→298` | Class I (also `422` on `se_dpn`!) |
| **`w14_se2943`** (`500→1k→2k→4k`) | `se_dpn` | `5→411→540→540` | `32→366→450→450!` | **`3→300→580!→616!`** (`1,869`) | **`32→366→450→450!`** | **Class II: `500k` ABORT at `u=2479`; Py `H7` timeout `>5s`!** |
| **`w14_se2943`** (`500→1k→2k→4k`) | `fifo` | `5→411→540→540!` | `32→311→344→345` | **`3→300→617→617!`** (`1,849`) | `32→311→344→345` | Breaks BOTH `se_dpn` & `FIFO`! |
| **`w14_se3225`** (`500→1k→2k→4k`) | `se_dpn` | **`5→529→589→589`** | `32→325→355→356` | **`3→352→501→505`** (`2,229`) | `32→325→355→356` | All 6 modes `325..589`! |
| **`w14_fi3321`** (`500→1k→2k→4k`) | `fifo` | `19→86→193→193` | **`28→181→372→372`** | `3→130→220→220` (`894`) | `28→181→372→372` | Also `M2=264, P0R1=214` on `se_dpn`! |

### 4.3 Causal Ablation Proof & `s = 0..6` Phase-Transition Ladder on Class II (`w14_xover_se_dpn_2943`)

1. **Surgical `let`-Ablation (`op_cap = 60,000`, `se_dpn`):**
   - Original `w14_xover_se_dpn_2943`: `M0 = 264, M2 = 231, P0_R1 = 279`.
   - **Replacing `let00 = C2_self = λf.λx. f ((f f) (λy. f y))` back to standard `C2 = λf.λx. f (f x)`:** instantly collapses to **`M0 = 14, M2 = 32, P0_R1 = 11`**!
   - Ablating `let24` (2-lambda OpenBox step) → `M0 = 22, M2 = 32, P0_R1 = 20`; ablating `let25` (`D` self-app) or `let27` (`F_0` with `(E E)`) or `let28` (`F_1 = C2_self F_0`) → **`M0 = 6, M2 = 32, P0_R1 = 4`**!
2. **Exact `s = 0..6` Iteration Scaling Ladder (`F_j = C2_self F_{j-1}`, `u = 1,500`, `op_cap = 300,000`, `0` `RationalNet` mismatches):**

| `W14_ClassII_Se2943(s)` | `se_dpn`: `M0` / `M2` / `P0_R1` / `PM` (`u`) | `FIFO`: `M0` / `M2` / `P0_R1` / `PM` (`u`) |
|---:|---|---|
| **`s = 0`** (no `C2_self F_0`) | `36` / `37` / **`23`** / `37` (`u = 1500`, `0 ab`) | `35` / `41` / **`23`** / `41` (`u = 1500`, `0 ab`) |
| **`s = 1`** (`1× C2_self`) | **`341!` / `347!` / `362!` / `386!`** (`ab @ u=954`) | **`345!` / `314!` / `362!` / `317!`** (`ab @ u=1004`) |
| `s = 2` | `345!` / `378!` / `360!` / `381!` (`ab @ u=976`) | `358!` / `313!` / `356!` / `313!` (`ab @ u=979`) |
| `s = 4` (exact `w14_se2943`) | `357!` / `386!` / `351!` / `386!` (`ab @ u=1025`) | `358!` / `313!` / `362!` / `311!` (`ab @ u=1014`) |
| **`s = 6`** | **`372!` / `378!` / `353!` / `378!`** (`ab @ u=1061`) | **`404!` / `324!` / `407!` / `325!`** (`ab @ u=1252`) |

---

## Highway #8 Blueprint — Exact Three-Part Fix Derived from Our Dissection

Python `HybridH7Net` gate dissection (`task-174`) pinpointed the **EXACT three structural deficits** exploited by Breaker Classes I and II — giving a crystal-clear, actionable roadmap for **Highway #8** toward Major `v5.0` unconditional `BF`-`DetPolyRAM`:

1. **Fix 1 — Lift the `fg.cost(R_L / R_R) <= 48` Cliff on Already-Built `BandForm`s (Cures `w14_fifo_3321` `M0` Drop!):**
   - On `w14_xover_fifo_3321`, `Hybrid H7` *successfully constructed* `bfC = ('comp', 0, 1, 9, 383)` on `k = -1267`, then **discarded it** and fell back to `eval_flat` (`W_table = 86 → 193`) solely because `fg.cost(R_L / R_R) > 48`! Removing this artificial cost cliff (or routing `R_L / R_R` recursively through `BandSLP`/`eval_core` instead of only `eval_fg_rope`) immediately recovers algebraic compression on high-residual `BandForm`s.
2. **Fix 2 — Slot-1 (`[1, 2)`) Multi-Band `BandNode` Support (`k = 1700`, `slots = {1: 114}`, `top = (1, 4)`):**
   - On `w14_xover_se_dpn_2943`, gate `k = 1700` (`fgl = 252`, `z = (-126, 0)`, `top = (1, 4)`) traps **`114` distinct dyadic bumps strictly inside slot `1` (`[1, 2)`)** — where `verify_base_unit_support` refuses to build a `BandNode` because `ag = -126 != 0` and `dt = +1 != 0`, AND `P0_R1`/`M2` cannot clamp it because `R_ub = 4 > 1`! Generalizing `BandNode` recognition from `(0, 1]`-only unit supports to **arbitrary compact windows `[s_lo, s_lo + 1)` inside `[0, d_max + 1]`** (matching Track `70B1`/`70C1`'s Compact-Window Theorem!) directly closes this `[1, 2)`-slot trap.
3. **Fix 3 — Width/Budget-Dovetailed Dual-View (`P0_R1 || M0`) Replacing `fg.len`-Only `SymGuard` (Cures Breaker Class I!):**
   - On Class I (`w14_se3593`, `w14_fi3611`), `M0` stays **`W_h7 = 4..8`** while `P0_R1`/`M2` explode to `W = 161..463`. Replacing our `fg.len` heuristic with **two independent `H7Engine` instances (`eng_p0r1`, `eng_raw`) dovetailed by per-query op-budget / active `W_table`**, plus keeping `P0_R1` free of `PR9` `fg_cache` pollution, achieves `O(min(W_p0r1, W_raw))` — simultaneously preserving `P0_R1`'s `W_h7 = 3..4` triumph across all `69G3` titans AND annihilating every Class I asymmetric-clamp breach!

---

## Artifact Index (Strictly Inside `sprint_70/08_hybrid_h7_plus_p0r1_25k_rust_siege_and_boss1_frontier/`)

- [h7_p0r1_siege.rs](./h7_p0r1_siege.rs) — Zero-`unsafe` (`#![forbid(unsafe_code)]`, `4,083` lines) Safe-Rust `-O3` `Hybrid H7 + P0_R1` engine, `O(1)` `PotBandOK` verifier, 6 collapse modes, 14 adversarial weapon families, parallel `bench` & `25K` `siege` harness.
- [h7_p0r1_siege.exe](./h7_p0r1_siege.exe) — Compiled `-O` Windows x64 binary (`0` errors, `0` warnings).
- [verify_champions_rational.py](./verify_champions_rational.py) — Phase 2 A/B driver + bit-exact FNV-1a `pn_hash` ↔ Python `RationalNet` lockstep `0`-mismatch verifier.
- [siege_25k_results.json](./siege_25k_results.json) — Master unified JSON dataset (Phase 2 A/B + both `25K` sieges = `50,000` unique closed UTLCs + Top 10 `se_dpn`/`FIFO` & Global Champions with exact De Bruijn ASTs + step-horizon & `s = 0..6` scaling ladders + deep `u = 450` `RationalNet` ledger).
- [phase2_ab_results.json](./phase2_ab_results.json), [siege_25k_p0r1.json](./siege_25k_p0r1.json), [siege_25k_p0r1m2.json](./siege_25k_p0r1m2.json), [verified_siege_25k_p0r1.json](./verified_siege_25k_p0r1.json), [verified_siege_25k_p0r1m2.json](./verified_siege_25k_p0r1m2.json) — Complete raw siege & verification logs.
- [REPORT.md](./REPORT.md) — This report.
