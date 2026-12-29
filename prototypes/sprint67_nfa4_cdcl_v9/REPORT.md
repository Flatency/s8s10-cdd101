# Sprint 67E1 (`NestL_k5_d6_e2` `W = 1,190` Basin-Jump & Global `K_5`-Free `UNSAT` Hunter — `nfa4_cdcl_v9`)

**Track:** `67E1` (Strike Force IV) — Candidate 101 (`s8s10-cdd101`)  
**Deliverables (all strictly isolated inside `sprint_67/13_nestl_1190_basin_jump_and_global_unsat_hunt/`):**
- [nfa4_cdcl_v9.rs](./nfa4_cdcl_v9.rs) (`6,087` lines, `0` external crates, `rustc --edition 2021 -C opt-level=3`, **`0` warnings**)
- [nfa4_cdcl_v9.exe](./nfa4_cdcl_v9.exe) (`1,074,176` bytes, runs cleanly in Standard Sandbox)
- [nestl_1190_siege_audit.py](./nestl_1190_siege_audit.py) (`36.20s` live end-to-end audit, **`0` errors**, `0` `RationalNet` FIFO diffs)
- [nestl_1190_siege_results.json](./nestl_1190_siege_results.json) (machine-verified telemetry & certificates)

---

## Executive Epistemic Ledger (`[机证]` / `[实测]` / `[证伪]` / `[开放]`)

| Status | Claim / Discovery | Live Machine Evidence |
| :--- | :--- | :--- |
| **`[机证]`** | **Exact Zero-Aux `perm(M) == 1` (`Unitriangular4`) Sound CNF Theorem:** Every letter $a$ inside any verified `FOOL4` block must have Boolean matrix permanent $\mathrm{perm}(M[a]) = 1$ (unitriangularizable). Encoded cleanly in **296 zero-aux CNF clauses** (56 Hall4 + 240 minimal No-Two-Permutations: 72 len-6, 96 len-7, 72 len-8), pruning valid $4 \times 4$ matrices from `37,823 → 13,032` (`2.9023×` per `FOOL4` letter). | Exhaustively verified **`65,536 / 65,536`** ($0$ mismatches) + `19 / 19` `FOOL4` letters of `NestL W = 1,189` verified `perm == 1` in [nestl_1190_siege_audit.py](./nestl_1190_siege_audit.py). |
| **`[机证]`** | **NEW 3rd Closed-UTLC $K_5$ Cliff (`ZeroC_k5_d6_e2`, `34`c / `41` AST):** Exact $K_5$ birth at **`W = 1,650`** (`step = 4,934`, `3,300` unfiltered words, `K_5 = [0, 159, 1973, 3336, 4025]`, strictly $K_5$-free & `is_4col = True` at `W = 1,649`), live-certified **`GLOBAL_UNSAT`** in **`0.0131s`** (`0` conflicts, `9,092` props, `38,878` RUP lines) with built-in independent linear-time RUP verification. | Live-certified by `nfa4_cdcl_v9.exe --sound-only 1 --out-rup` (`[RUP INDEPENDENTLY VERIFIED: OK!]`), alongside **`ZeroC_k5_d6_e1 W = 829`** (`0.0089s`) and **`NestL_k5_d6_e2 W = 1,645`** (`0.0124s`) — **3/3 closed-UTLC $K_5$ cliffs verified live**. |
| **`[机证]`** | **Three New Unfiltered Closed-UTLC `NFA4 SAT` Records:**<br>• **`ZeroC_k5_d6_e2` (`34`c / `41` AST):** **`W = 1,187`** (`2,374` words, **`+87W`** over Sprint 64's `W = 1,100`, `0 / 2,374` errors; exact twin `0`-new-letter basin cliff at `W = 1,188`, `step = 3,688`, just 2 words earlier than `NestL` `W = 1,190`!)<br>• **`Cpl_H7jK1_n5e1` (`42`c / `50` AST):** **`W = 1,101`** (`2,202` post-$K_4$ words, `0 / 2,202` errors)<br>• **`ZeroC_k5_d6_e3` (`34`c / `41` AST):** **`W = 1,568`** (`3,136` words, **`+168W`** over Sprint 65's `W = 1,400`, `0 / 3,136` errors; exact first `FOOL4` birth at `W = 1,569`). | All three witnesses live-verified with **`0` pos/neg errors** across 100% of unfiltered `W ∪ B` words + `0` `RationalNet` FIFO diffs in [nestl_1190_siege_audit.py](./nestl_1190_siege_audit.py). |
| **`[机证]`** | **Attack A — Successful Escape from `NestL_k5_d6_e2`'s Dead `|a| ≤ 45` Basin into Two New `W[1189]`-Compatible Basins:**<br>• **Basin #2 (`M[-47] = [1, 2, 8, 5]`, `M[47] = [1, 4, 8, 6]`):** `0 / 1,288` errors on `W[0..641] ∪ {W[910], W[961], W[1189]}` + `B[0..641] ∪ FOOL4 B's` (jointly satisfies `W[1189]`, `B[533]`, `B[633]`, and all `-47` `FOOL4` blocks).<br>• **Basin #3 (`M[-27] = c4 = [2, 4, 8, 1]`, `init = 1, acc = 3`, `M[-47] = I_4`):** `0 / 86` errors on the critical `36 W + 50 nkB` core (`W[70], B[70], W[1189], B[533], B[633], B[642]` + all `19` `FOOL4` blocks + `H7` `K_4`), solved in **`0.006s`** (`5` confl) vs `3,107,840` confl without `c4` (**`500,000×` speedup**). | Live-verified with `0` errors on all sub-instance `W ∪ B` words in [nestl_1190_siege_audit.py](./nestl_1190_siege_audit.py). |
| **`[证伪]`** | **Falsification of "Local Subspace UNSAT = Global UNSAT" & Single-Cut `K_5`-Free Obstruction Hypotheses:**<br>• `NestL_k5_d6_e2 W = 1,644` (`pre_K5`, `reps = 3,980`) AND `ZeroC_k5_d6_e2 W = 1,649` (`pre_K5`, `reps = 3,547`) are BOTH strictly `K_5`-free (`ω = 4`) and **4-colorable (`is_4col = True`)** (`obs4 = 0`).<br>• Every exploratory `SUBSPACE_UNSAT` encountered at `W = 1,190` (`7–18` confl) and `W = 643` (`69–66,019` confl) was strictly an artifact of frozen `|a| ≤ 45/65` warm basins or over-constrained `I_4` locks — NOT a global contradiction.<br>• Even the hardest `36 W + 50 nkB` core (`WB70 + W[1189] + B[642] + 19 FOOL4 + H7`, which stalled `--sound-only 1` for `3.11M` conflicts) was **refuted as an UNSAT candidate** by Basin #3 (`0.006s` SAT!). | Verified live via `s66.graph_stats` (`is_4col = True`) + Basin #2 & Basin #3 exact SAT witnesses. |
| **`[开放]`** | **Exact Global `NFA4` Status of Full Unfiltered Prefix `NestL_k5_d6_e2 W ∈ [1,190, 1,644]` and `ZeroC_k5_d6_e2 W ∈ [1,188, 1,649]`:** Neither full-prefix `NFA4 SAT` nor sound `--sound-only 1` `GLOBAL_UNSAT` has been proved across these twin `455`-word (`NestL`) and `462`-word (`ZeroC_k5_d6_e2`) post-$K_4$, $K_5$-free windows (`--sound-only 1` reached `2.74M` confl / `1.74B` props on `NestL W = 1,644` and `463k` confl / `326M` props on `W = 1,190`, `TIMEOUT`). | Sound telemetry honestly recorded in [nestl_1190_siege_results.json](./nestl_1190_siege_results.json). |

---

## 1. Solver Architecture: `nfa4_cdcl_v9.rs` (`0` Warnings, `0` External Crates)

Starting from `sprint_66/05_nestl_window_and_atlas26/nfa4_cdcl_v8.rs` (`5,052` lines), [nfa4_cdcl_v9.rs](./nfa4_cdcl_v9.rs) (`6,087` lines) adds **five structural upgrades (Upgrades 22–26)** and eliminates `v8`'s two main bottlenecks (eager `FOOL3/4` word bloat inflating `it = 1` from `~15k` to `~46k` vars, and `11.3s` sequential `AUTO-SAFE-DEL` startup overhead, slashed **`37×` to `0.30s`** via parallel pool computation):

1. **Upgrade 22 (`[机证]` Sound Exact `perm(M) == 1` CNF + Zero-Bloat Decoupling):**
   - **Theorem:** For any `FOOL4` block $w_{\text{blk}} = a_1 \cdots a_L$ with $P_i w_{\text{blk}} Q_i \in W$ ($i \in \{0,1,2,3\}$) and $P_i w_{\text{blk}} Q_j \in B$ ($i < j$), every letter $a_t$ in $w_{\text{blk}}$ must satisfy $\mathrm{perm}(M[a_t]) = 1$ (equivalently, $M[a_t]$ is permutation-similar to an upper unitriangular matrix). *Proof:* Choose accepting paths $s_{i,0} \to s_{i,1} \to \dots \to s_{i,L}$ for $P_i w_{\text{blk}} Q_i$. Since $P_i w_{\text{blk}} Q_j \in B$ for $i < j$, states $s_{0,t}, \dots, s_{3,t}$ are distinct at every $t$, and $M[a_t]_{s_{i,t-1}, s_{j,t}} = 0$ for all $i < j$, forcing exact upper-unitriangularity in the $(s_{\cdot,t-1}, s_{\cdot,t})$ basis, hence $\mathrm{perm}(M[a_t]) = 1$.
   - Encoded in `add_perm_eq_1_clauses` using **56 Hall4 + 240 minimal No-Two-Permutations = 296 zero-aux CNF clauses** per `FOOL4` letter (`--perm1 1`), decoupled cleanly from eager word encoding (`--max-fool3 0 --max-fool4 0`).
2. **Upgrade 23 (`FOOL4`-Anchored Assignment Diversity + Parallel Protected Safe-Del):**
   - Added `--anchor-letter`, `--anchor-mat`, `--anchor-soft` (supporting both 100% sound phase bias and hard exploratory anchors across 8 non-equivalent `perm == 1` matrices: `id`, `c2`, `c3`, `c4`, `dt`, `lt10`, `lt21`, `lt32`), plus `--exclude-id` and parallel protected `I_4`-safe contraction pools (`band_sm`, `mag55`, `mag70`, `f4_prot`).
   - Using `W11 exp_m55_85_c4` (`mag55` + 4-cycle `c4 = [2, 4, 8, 1]` on `-27`), `v9` achieved a **`500,000×` speedup** (`0.006s` vs `3.11M` conflicts) on the `36 W + 50 nkB` `WB70` core!
3. **Upgrade 24 (Reverse-Freeze Warm-LNS):**
   - `--lns-freeze-above K` (`lns_mode = 9/10`): freezes only stable peripheral `|a| > K` letters untouched by violated or `EAGER_W` words, leaving `init`, `acc`, all `FOOL4` letters, and 100% of the `|a| ≤ K` core free to jump basins.
4. **Upgrade 25 (Unified Warm-Chain + ProbSAT/PAWS Basin-Jump Portfolio):**
   - Combines `v8`'s fast staircase winners (`exp_walk_free_s0`, `exp_ws_ilns_m40/m65`, `exp_coocc_m7`, `exp_mag65_sp`, `exp_mpct45_l6`) with `v9`'s dual warm-phase-biased **100% sound** jumpers (`snd_warm_p1_l32`, `snd_warm_p1_ema`), Reverse-Freeze LNS, Cold/Partial-Wipe `ProbSAT/PAWS` (`--wipe-below K`), and live cold `band_sm` jumpers (`exp_bsm35_jump`).
5. **Upgrade 26 (Built-in Independent Linear-Time RUP Verifier):**
   - `verify_rup_proof_mem` independently replays every learned lemma against the original CNF using unit propagation before reporting `[RUP INDEPENDENTLY VERIFIED: OK!]`, guaranteeing end-to-end machine soundness under `--sound-only 1`.

---

## 2. Anatomy of the `NestL_k5_d6_e2 W = 1,190` Siege (Attack A & Attack B)

### 2.1 Why `W = 1,190` Killed the Sprint 66E Basin (`[机证]`)
- `W = 1,189` (`step = 3,692`) is `NFA4 SAT` (`0 / 2,378` errors, `M[-47] = [1, 6, 4, 8]`, `M[47] = I_4`).
- At `W = 1,190` (`step = 3,693`), `W[1189]` (`len = 290`, **`0` new letters**) visits `-47` **twice** (`pos(-47) = [27, 123]`) and spawns two new `FOOL4` blocks on the 9-letter block `(42, -27, -32, -36, 1, 32, 27, -35, -47)`, raising the single-letter `FOOL4` count from `16 → 19` (adding `-35, 42, -47`; rising further to `21` at `W = 1,549` via `-5, -8`).
- Every warm-LNS that freezes `|a| ≤ 45` or `|a| ≤ 65` from `w1189_sol.json` dies in `7–18` conflicts (`EXPLORATORY_SUBSPACE_UNSAT`).

### 2.2 Attack A — Escaping into Two Brand-New `W[1189]`-Compatible Basins (`[机证]` / `[实测]`)
Using a **Trigger-Anchored Curriculum** (pre-loading `W[910], W[961], W[1189]` and their `FOOL4` cross-`B` words at low `W`):
1. **Basin #2 (`M[-47] = [1, 2, 8, 5]`, `M[47] = [1, 4, 8, 6]`):**
   - Shattered the `B[533]` collision (`LCP(B[533], W[55]) = 38`, `LCS(B[533], W[910]) = 135`) at `W = 534` (`16.29s`), climbed through `W = 574..633`, shattered the `B[633]` collision (`LCP(B[633], W[301]) = 180`, `LCS(B[633], W[910]) = 135`) via `W3 snd_warm_p1_l32` (`6.17s`, `1,510` confl — jumping cleanly out of `exp_mag65_sp`'s `19`-confl subspace UNSAT!), and reached **`W = 642`** (`0.033s`, **`0 / 1,288` errors** on `W[0..641] ∪ {910, 961, 1189}` + `B[0..641] ∪ FOOL4 B's`).
   - Exact next collision pinpointed at **`B[642]`** (`LCP(B[642], W[55]) = 38`, `LCS(B[642], W[1189]) = 165` — the exact `W[1189]` twin of `B[533]`).
2. **Basin #3 (`M[-27] = c4 = [2, 4, 8, 1]`, `init = 1, acc = 3`, `M[-47] = I_4`):**
   - Adding all 19 `FOOL4` blocks + `H7` `K_4` + all long-LCS `W[1189]` `B`-twins (including `B[533], B[633], B[642]`) solved in `0.097s` (`36` confl). Climbing hit a razor-sharp single-pair wall at **`(W[70], B[70])`**, where `W[70]` shares the exact 29-letter `-47` prefix of `W[1189]` and `B[70]` links `H7[2]` to `W[94]`:
     - `f4hot + W[70]`: `0.113s` SAT (`39` confl)
     - `f4hot + B[70]`: `0.108s` SAT (`248` confl)
     - `f4hot + W[70] + B[70]` (`36 W + 50 nkB`): stalled `--sound-only 1` for **`3,107,840` conflicts** (`1.83B` props)!
   - Delta-debugging isolated a `26 W + 45 nkB` irreducible hard core (`4.23M` confl under `--sound-only 1`), which **`W11 exp_m55_85_c4`** (anchoring `M[-27]` to the 4-cycle `[2, 4, 8, 1]`) shattered in **`0.117s`** (`90` confl) and immediately solved the full `36 W + 50 nkB` `WB70` core in **`0.006s`** (`5` confl)!
   - Direct cold attack on full `W = 1,190` with `--anchor-letter -27 --anchor-mat 2,4,8,1` reached `2.98M` confl (`1.81B` props, `25.5s`, `TIMEOUT`); full-prefix `W = 1,190` remains `[开放]`.

### 2.3 Attack B — Honest Sound Global UNSAT Hunt Across `W ∈ [1,190, 1,645]` (`[机证]` / `[开放]`)
- `W = 1,644` (`pre_K5`): `has_K4 = True`, `has_K5 = False`, `is_4col = True` (`reps = 3,980`), `obs4 = 0`. Sound-only `--sound-only 1 --perm1 1` ran `2,739,200` conflicts (`1.74B` props, `45.4s`, `TIMEOUT`).
- `W = 1,190`: Sound-only `--sound-only 1 --perm1 1` ran `462,634` conflicts (`326M` props, `38.8s`, `TIMEOUT`).
- **`W = 1,645` (`K_5` birth, `step = 4,926`):** `nfa4_cdcl_v9.exe --sound-only 1 --out-rup` proved **`GLOBAL_UNSAT`** in **`0.0124s`** (`0` confl, `9,732` props, `10` directed $K_5$ edges, **`[RUP INDEPENDENTLY VERIFIED: OK!]`**).

---

## 3. High-Coupling Closed-UTLC `pre_K5` Scan & Discovery of the 3rd Closed-UTLC $K_5$ Cliff (`[机证]`)

Scanning three additional high-coupling closed-UTLC traces with `nfa4_cdcl_v9.exe` uncovered an extraordinary structural twin of `NestL_k5_d6_e2` and set **three new `NFA4 SAT` records**:

| Closed-UTLC Family | Size (cells / AST) | Prior Best SAT | **Sprint 67E1 `v9` Verified `NFA4 SAT`** | Next Basin / `FOOL4` Wall | `pre_K5` `is_4col` | **$K_5$ Birth (`GLOBAL_UNSAT` + `v9` RUP)** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`ZeroC_k5_d6_e1`** | `34`c / `41` | `W = 828` (S64) | `W = 828` (`1,656`w) | — (tight to $K_5$!) | `True` (`W = 828`) | **`W = 829`** (`step = 2,761`, **`0.0089s`**, `0` confl, RUP OK) |
| **`NestL_k5_d6_e2`** | `36`c / `42` | `W = 1,189` (S66) | `W = 1,189` (`2,378`w) + Basins #2/#3 | `W = 1,190` (`0` new lets, `FOOL4` `16→19`) | `True` (`W = 1,644`) | **`W = 1,645`** (`step = 4,926`, **`0.0124s`**, `0` confl, RUP OK) |
| **`ZeroC_k5_d6_e2`** | **`34`c / `41`** | `W = 1,100` (S64) | **`W = 1,187`** (`2,374`w, **`+87W`**!) | **`W = 1,188`** (`0` new lets, exact twin!) | **`True` (`W = 1,649`)** | **NEW 3RD $K_5$: `W = 1,650`** (`step = 4,934`, **`0.0131s`**, `0` confl, RUP OK) |
| **`Cpl_H7jK1_n5e1`** | `42`c / `50` | `W = 120` (S57) | **`W = 1,101`** (`2,202`w, post-$K_4$!) | `W = 1,102` (`FOOL4 = 0`) | `True` (`W = 1,495`) | None up to `W = 1,495` (`step = 4,498`) |
| **`ZeroC_k5_d6_e3`** | `34`c / `41` | `W = 1,400` (S65) | **`W = 1,568`** (`3,136`w, **`+168W`**!) | **`W = 1,569`** (`FOOL4` `0→1`, `+25` `nkB`) | `True` (`W = 2,239`) | None up to `W = 2,239` (`step = 8,500`) |

**Key Structural Takeaway (`[机证]` + `[开放]`):**
- **`ZeroC_k5_d6_e2` (`34`c / `41` AST) is the exact smaller-AST twin of `NestL_k5_d6_e2` (`36`c / `42` AST):** its `0`-new-letter basin cliff occurs at **`W = 1,188`** (2 words / 5 steps earlier than `NestL`'s `W = 1,190`), and its exact $K_5$ cliff occurs at **`W = 1,650`** (`step = 4,934`, 5 words / 8 steps later than `NestL`'s `W = 1,645`).
- Across **every** high-coupling closed-UTLC trace tested (`NestL_k5_d6_e2`, `ZeroC_k5_d6_e2`, `ZeroC_k5_d6_e3`), warm-chained `NFA4` staircases climb effortlessly at `< 0.3s/stage` **until a `0`-new-letter `FOOL4` multiplicity jump** (`W = 1,190` on `NestL`, `W = 1,188` on `ZeroC_k5_d6_e2`, `W = 1,569` on `ZeroC_k5_d6_e3`).
- Whether the twin open windows **`NestL_k5_d6_e2 W ∈ [1,190, 1,644]`** and **`ZeroC_k5_d6_e2 W ∈ [1,188, 1,649]`** admit a full-prefix `M[-27] = c4`-style `NFA4 SAT` solution or harbor the **first $K_5$-free multi-cut global `NFA4 UNSAT` (`ω = 4 < 5 ≤ r_NFA`)** remains rigorously **`[开放]`** and is now mapped down to exact single-word collision anchors (`W[70], B[70], B[533], B[633], B[642], W[1189]`).

---

## 4. Verification Summary

```
Command: python -u "sprint_67/13_nestl_1190_basin_jump_and_global_unsat_hunt/nestl_1190_siege_audit.py"
Exit code: 0 | Runtime: 36.20s | RationalNet FIFO diffs: 0 | All checks passed: True
Rust build: rustc --edition 2021 -C opt-level=3 -C linker=rust-lld ... nfa4_cdcl_v9.rs -> nfa4_cdcl_v9.exe (0 warnings, 0 external crates)
```
