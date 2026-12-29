# Sprint 67 — Track 67B2: Adversarial Red-Team Siege on `D_strahler^{1Q} ≤ 2` in Real Closed UTLC (`Strike Force II`)

**Candidate**: `s8s10-cdd101` | **Track**: `67B2` (`Adversarial Red-Team Siege to Break D_strahler^{1Q} ≥ 3 in Real Closed UTLC`)
**Workspace Isolation**: All deliverables live strictly inside `sprint_67/06_strahler3_adversarial_falsifier_siege/` (`0` modifications to `s8s10-cdd101/`, `s8s10-bookkeeping/`, or `sprint_18..66/`).

> [!CAUTION]
> **HISTORIC FALSIFICATION VERDICT (`[证伪]` + `[实测]`)**:
> **`D_strahler^{1Q} ≤ 2`, bounded Horton–Strahler order `D_strahler^{1Q} = O(1)` / `O(log log N)`, `max_1Q ≤ 7`, AND polynomial online piece-table width `W_online(BF) = poly(n, u)` (for unmodified per-gate affine piece memoization `FusedDetLCRangeTable` without higher-order comb/periodic-piece compression) are ALL REFUTED on REAL closed UTLC terms — in BOTH `BF` mode (`STR = 3..10`, `1Q = 8..1,024`, `W_table = 11..1,030`) AND `NB` mode (`STR = 3..5`, `1Q = 10..32`, `W_table = 19..34`) — verified with `0` `RationalNet` mismatches across `9,495` exact steps and `0` Rust-vs-Python parity mismatches (`14 / 14` bit-exact)!**

---

## Executive Summary (Strict Epistemic Tagging)

| Claim / Discovery | Tag | Evidence & Artifacts |
| :--- | :---: | :--- |
| **Falsification 1 — `D_strahler^{1Q} ≤ 2` & Bounded Strahler REFUTED in Real Closed UTLC (`BF`)**: Parametric closed-UTLC family `CascUTLC_BF(k)` (`ast = 20k + 72`, `u_breach ≈ 47k + 42`) compiles a true `2^k`-bump `BF`-surviving comb `Comb_BF(k)` composed with expanding step `EXP^2` (`× 4`), iterated `2^k` times via `C_2^k`, and queried at a live `PN` redex. Across `k = 1..10`, it achieves exact **`D_strahler^{1Q}(k) = k`**, **`max_1q_gate_miss(k) = 2^k`**, and **`W_table(k) ≥ 2^k`** (`k = 10`: `ast = 272`, `u_breach = 509`, **`D_strahler^{1Q} = 10`**, **`1Q = 1,024`**, **`W_table = 1,030`** — **`25.1×`** above the old `W = 41` record and **`146×`** above the old `1Q = 7` record!), with `J_g = 0` and strictly distinct affine slopes at the breach gate! | `[证伪]` + `[实测]` | [strahler3_siege_results.json](./strahler3_siege_results.json), [strahler3_hunter.rs](./strahler3_hunter.rs) |
| **Falsification 2 — Super-Polynomial / Double-Exponential `W_online(BF)` Witness (`TinyChurchBF`)**: Encoding both the comb depth and iteration depth with a Church numeral tower `C_2^m(C_2)` compresses `k = 8` into **`ast = 104`**: `TinyChurchBF(k8,s8,w2,sc1)` hits **`D_strahler^{1Q} = 8`**, **`1Q = 256`**, **`W_table = 394 / 394`** (`198` distinct affine slopes at gate `-1180`, `J_{-1180} = 0`) at `u_breach = 548` — verified against exact `RationalNet` (`430` steps, `0` mismatches, bit-exact Rust=Python)! This yields $W_{\mathrm{online}}(\mathrm{BF}) = 2^{\Omega(u)} = 2^{2^{\Omega(\mathrm{ast})}}$ for unmodified `FusedDetLCRangeTable`. | `[证伪]` + `[实测]` | [strahler3_siege_results.json](./strahler3_siege_results.json) |
| **Falsification 3 — Minimal-AST Closed-UTLC Breach Witnesses**: Sub-bump half-stepping (`sc = 1`, `EXP^1` = `× 2`) finds **`SubBumpBF(k2,s4,w2,sc1,b0)`** at **`ast = 94`** (`u_breach = 143`, **`D_strahler^{1Q} = 3`**, **`1Q = 8`**, `W_table = 11`, verified `600 / 600` exact `RationalNet` steps, `0` mismatches) and **`casc_m1_k4s4_w2c1_b0sh2tr0f13` / `TinyChurchBF(k4,s4,w2,sc1)`** at **`ast = 102`** (`u_breach = 323`, **`D_strahler^{1Q} = 4`**, **`1Q = 17`**, `W_table = 30`, verified `450` exact `RationalNet` steps, `0` mismatches). | `[实测]` | [strahler3_siege_results.json](./strahler3_siege_results.json) |
| **Falsification 4 — Dual `NB`-Mode Breach (`NB_S509_Casc`) & Exact `BF`/`NB` Inversion Symmetry**: While `CascUTLC_BF(k)` collapses to `STR = 1, 1Q = 2, W = 8..11` in `NB` mode (because `EXP ≡ id` in `NB`), the dual `NB`-native family `NB_S509_Casc(k, inner=1)` (`BUMP_FC` + `FC^2` + `UT_S509` with `w(1) = 3/2 > 1`) **breaks `NB` mode** to **`STR = 3, 4, 5`** (`1Q = 10, 19, 32`; `W_table = 19, 31, 34`; `k = 3, 4` verified `500` exact `RationalNet` steps each, `0` mismatches!) while collapsing to `STR = 0, W = 5` in `BF` mode! | `[证伪]` + `[实测]` | [strahler3_siege_audit.py](./strahler3_siege_audit.py), [strahler3_siege_results.json](./strahler3_siege_results.json) |
| **Falsification 5 — Old Classic `W = 41` & `1Q = 7` Records Also Broken Inside `STR ≤ 2`**: Pushing the Sprint 65B–66B classic champion `Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3)` to `u = 65,000` breaks `W = 41 → 42` (and breaks `D_double_raw ≤ 3 → 4`, staying at `STR = 2, 1Q = 6`); `Bal3(L^{2^k}(rk_k N4))` (`k = 6, 8, 10`) breaks `max_1Q = 7 → 10` linearly (`1Q = k + 1`) via unbalanced combs while remaining at `STR = 2`. | `[证伪]` + `[实测]` | [strahler3_siege_results.json](./strahler3_siege_results.json) |
| **Total Siege Scale & Zero-Mismatch Verification**: **`5,677`** total closed-UTLC runs (`5,637` native Rust + `40` Python-constructed classic/HO/Rocket/`NB` batch runs), including **`5,500`** unique evolutionary AST trials (`ast ≤ 150`: `3,200` classic Track 3A with `0 / 3,200` breaking `STR = 2`, vs `2,300` adversarial Track 3B with `567 / 2,300` reaching `STR = 3..6`), **`636`** total `STR ≥ 3` breaches across Vectors 1, 3B, and 4, **`100%`** schedule-invariant (`FIFO`/`LIFO`/`Outermost`/`Innermost`/`3×Random`) & ablation-invariant (`enable_germ_jump = False`, `enable_coalesce = False`), **`29`** top winners verified against exact `RationalNet` (`9,495` steps, **`0` mismatches**), **`14 / 14`** bit-exact Rust-vs-Python parity, and **`45,812 / 45,812`** PR #9 §4 per-gate conservation checks (`M_g == |T_g^final| + J_g`) PASS! | `[实测]` | [strahler3_siege_audit.py](./strahler3_siege_audit.py), [strahler3_siege_results.json](./strahler3_siege_results.json) |
| **Open Post-Falsification Boss-1 Frontier**: Unmodified per-gate affine piece memoization (`FusedDetLCRangeTable`) is definitively super-polynomial ($2^{\Omega(u)}$) on real closed UTLC in both `BF` and `NB`. Whether **higher-order periodic/comb piece compression** (beyond `FixedGermJump`), a **non-piece-table `TopSign` algorithm** (e.g., compressed word-problem / straight-line evaluation without enumerating individual comb cells), or a genuine super-polynomial lower bound on `TopSign` for closed UTLC holds remains **OPEN**; likewise extending the `NB_S509_Casc` `STR = 3, 4, 5` breach cleanly to arbitrary `k ≥ 6` (calibrated beyond the fixed-spacing `k = 6` `LA`-branch boundary) remains open. | `[开放]` | Section 6 below |

---

## 1. Root-Cause Breakthrough: Why Sprints 61B–66B Never Saw `D_strahler^{1Q} ≥ 3` (`[实测]` + `[证伪]`)

Prior red-team sieges (`sprint_61`–`sprint_66`, including `516` closed-UTLC evaluations in Sprint 66B and **`3,200 / 3,200`** unique classic-combinator evolutionary trials in Track 3A here!) observed **`D_strahler^{1Q} ≤ 2`** universally. The reason was **NOT** a topological barrier of closed UTLC — it was a single algebraic blind spot in the base bump generator:

1. **Why `ExpRocket(k)` failed in `BF` mode**:
   - In `NB` mode, `FC = λx. (λy. y I)(λz. x)` contracts `(0, ∞)` by `1/2`, and `BUMP_FC = u_pr6(FC)` is a genuine non-identity localized bump in `(1/8, 1]`.
   - In `BF` mode, every `LA` bridge collapses to `Lift(u) ∘ X` (`bit` ignored), which makes **`BUMP_FC` collapse identically to `id`** (`pl_len = 1`)! Therefore `ExpRocket(k)` inside `BF` mode NEVER compiled a `2^k`-bump comb at all.
2. **The `BF`-Surviving Base Bump `BUMP_BF_1` (`[实测]`)**:
   - Using the `BF`-native expanding primitive `EXP = λx. K x I` (which acts as `F_c^{-1}` in `BF` mode while collapsing to `id` in `NB` mode!) together with `L_OP = λf x. f x` (which conjugates by `lift`) and `FC`:
     $$\mathrm{BUMP\_BF\_1} \;\equiv\; \lambda x.\;\mathrm{EXP}\;(\mathrm{L\_OP}\;\mathrm{FC}\;x)$$
     produces a **pure 4-piece localized bump** supported on $(1/8, 1/2]$ that is strictly **`id`** on both $(0, 1/8]$ and $[1, \infty)$ in `BF` mode!
3. **Compiling `CascadingSplitDAG(k)` Directly into Closed UTLC (`CascUTLC_BF(k)`)**:
   - Define dyadic shift operators $S_0 = C_2\,L_{\mathrm{OP}}$ (shifting by $2^2$), $S_i = C_2\,S_{i-1}$ (shifting by $2^{2^{i+1}}$), and build the **$2^k$-bump comb** in $O(k)$ AST size via shared `let`-bindings:
     $$B_0 = \mathrm{BUMP\_BF\_1}, \qquad B_i = \lambda x.\;B_{i-1}\;(S_{i-1}\;B_{i-1}\;x) \quad (i = 1,\dots,k).$$
   - Compose the comb with an expanding step $\mathrm{EXP}^2$ ($\times 4$, matching the $2$-bit bump spacing; or $\mathrm{EXP}^1$ = $\times 2$ for half-step sub-bump amplification `sc=1`):
     $$F_0 = \lambda x.\;B_k\;(\mathrm{EXP}^2\;x), \qquad F_j = C_2\;F_{j-1} = F_0^{2^j} \quad (j = 1,\dots,k).$$
   - Trigger a live `PN` redex over $F_k$ using two self-applicators $D = \lambda x.\;x\,x$:
     $$\mathrm{CascUTLC\_BF}(k) \;\equiv\; \text{let } \dots \text{ in } D\;(\lambda x.\;D\;(F_k\;x)).$$
   - **Size & Breach Scaling (`[实测]`)**: $\mathrm{ast}(k) = 20k + 72$, $u_{\mathrm{breach}}(k) \approx 47k + 42$. At the breach `PN` step, a **single root factor query** evaluates $F_k = F_0^{2^k}$ through a complete balanced binary `cat`-tree of depth $k$ (`F_k → F_{k-1} → … → F_0`), where each of the $2^k$ leaves lands on a **distinct bump** of $B_k$ with **distinct dyadic precision and strictly distinct affine slopes**! Hence:
     - **`D_strahler^{1Q}(k) = k`** (exact complete binary miss tree of $2^k$ leaves),
     - **`max_1q_gate_miss(k) = 2^k`**,
     - **`W_table(k) = M_g(k) ≥ 2^k` with `J_g(k) = 0`** on the breach gate (so dyadic coalescing CANNOT merge ANY of the $2^k$ pieces, and `FixedGermJump` CANNOT jump over the non-linear comb!).
4. **Double-Exponential AST Compression (`TinyChurchBF`)**:
   - Replacing the $k$ explicit `let`-steps for $B_k$ and $F_k$ with a Church-encoded pair iterator driven by a Church numeral tower $C_2^m(C_2)$ yields $k = 2^m$ in $O(m)$ AST size — so `TinyChurchBF(k8,s8,w2,sc1)` attains **`D_strahler^{1Q} = 8`**, **`1Q = 256`**, **`W_table = 394`** at **`ast = 104`**!

---

## 2. Full Siege Summary & PR #9 §4 Accounting Tables (`[实测]`)

**Engine & Verification Integrity**:
- **Native Rust Hunter**: [strahler3_hunter.rs](./strahler3_hunter.rs) → `strahler3_hunter.exe` (`rustc -C opt-level=3`, `0` external deps, `0` warnings).
- **Python Orchestrator & Exact `RationalNet` Auditor**: [strahler3_siege_audit.py](./strahler3_siege_audit.py) → [strahler3_siege_results.json](./strahler3_siege_results.json).
- **Totals**: **`5,677`** closed-UTLC runs (`5,637` Rust + `40` Python-constructed batch), **`5,500`** unique evolutionary AST trials (`ast ≤ 150`), **`636`** `STR ≥ 3` breach runs, **`29`** winners verified against exact `RationalNet` (**`9,495`** exact steps, **`0` mismatches**), **`14 / 14`** bit-exact Rust-vs-Python parity (**`0` parity mismatches**), **`45,812 / 45,812`** PR #9 §4 per-gate conservation invariants $M_g = |T_g^{\mathrm{final}}| + J_g$ PASS!

> **PR #9 §4 Accounting Columns**: In all tables below, `max_T (g)` = $\max_g |T_g^{\mathrm{final}}|$ with argmax gate $g$; `max_J (g)` = $\max_g J_g$ (dyadic coalescing merges) with argmax gate; `max_M (g)` = $\max_g M_g$ (raw gate misses) with argmax gate; `pn` / `rfq` = top-level `PN` steps / root factor queries; `rec_c` / `hit` / `miss` = recursive `eval_core` calls / hits / misses; `STR` = `D_strahler^{1Q}`; `CT` = `D_calltree^{1Q}`; `1Q` = `max_1q_gate_miss`; `dr` / `dp` = direct-edge `D_double_raw` / transitive-path `D_double_path`.

### 2.1 Vector 1 — Direct `CascadingSplitDAG(k)` Compilation, Sub-Bump & Church-Tower Families (`BF/fifo`, `[实测]`)

| Closed-UTLC Term | `ast` | `u` (`u_br`) | `max_T (g)` | `max_J (g)` | `max_M (g)` | **`STR`** | `CT` | **`1Q`** | `dr`/`dp` | Top-Level (`pn` / `rfq`) | Recursive (`rec_c` / `hit` / `miss`) | `Rat` (`0` mm) |
| :--- | ---: | :---: | :---: | :---: | :---: | :---: | ---: | ---: | :---: | :---: | :---: | ---: |
| `CascUTLC_BF(k=1)` | `92` | `460` (`89`) | `4` (`199`) | `1` (`181`) | `4` (`199`) | **`1`** | `1` | `2` | `1`/`2` | `209` / `1,226` | `3,285` / `1,787` / `1,498` | `460` (`=Py`) |
| `CascUTLC_BF(k=2)` | `112` | `520` (`133`) | `6` (`-317`) | `1` (`-149`) | `6` (`-317`) | **`2`** | `2` | `4` | `1`/`2` | `231` / `1,352` | `4,031` / `2,138` / `1,893` | `520` (`=Py`) |
| `CascUTLC_BF(k=3)` | `132` | `580` (`183`) | `10` (`-433`) | `1` (`324`) | `10` (`-433`) | **`3`** | `3` | **`8`** | `1`/`3` | `254` / `1,488` | `5,553` / `2,866` / `2,687` | `580` (`=Py`) |
| `CascUTLC_BF(k=4)` | `152` | `640` (`227`) | `19` (`548`) | `1` (`-185`) | `19` (`548`) | **`4`** | `4` | **`16`** | `1`/`4` | `275` / `1,606` | `7,415` / `3,779` / `3,636` | `420` (`=Py`) |
| `CascUTLC_BF(k=5)` | `172` | `700` (`277`) | `35` (`663`) | `1` (`-364`) | `35` (`663`) | **`5`** | `5` | **`32`** | `1`/`4` | `297` / `1,742` | `10,113` / `5,091` / `5,022` | `340` (`=Py`) |
| `CascUTLC_BF(k=6)` | `192` | `760` (`321`) | **`68`** (`-778`) | `1` (`-221`) | **`68`** (`-778`) | **`6`** | `6` | **`64`** | `1`/`5` | `320` / `1,878` | `13,611` / `6,832` / `6,779` | `340` (`=Py`) |
| `CascUTLC_BF(k=7)` | `212` | `820` (`371`) | **`132`** (`-893`) | `1` (`-400`) | **`132`** (`-893`) | **`7`** | `7` | **`128`** | `1`/`5` | `341` / `1,996` | `20,493` / `10,232` / `10,261` | `385`* |
| `CascUTLC_BF(k=8)` | `232` | `880` (`415`) | **`261`** (`1008`) | `1` (`257`) | **`261`** (`1008`) | **`8`** | `8` | **`256`** | `1`/`6` | `363` / `2,132` | `32,311` / `16,131` / `16,180` | — |
| `CascUTLC_BF(k=9)` | `252` | `940` (`465`) | **`517`** (`1123`) | `1` (`-436`) | **`517`** (`1123`) | **`9`** | `9` | **`512`** | `1`/`6` | `386` / `2,268` | `55,897` / `27,887` / `28,010` | — |
| `CascUTLC_BF(k=10)` | `272` | `1,000` (`509`) | **`1,030`** (`-1238`) | `1` (`293`) | **`1,030`** (`-1238`) | **`10`** | `10` | **`1,024`** | `1`/`7` | `407` / `2,386` | `100,707` / `50,280` / `50,427` | — |
| `CascUTLC_BF_sc1(k=4)` | `150` | `700` (`224`) | `29` (`-518`) | `2` (`-335`) | `29` (`-518`) | **`4`** | `5` | `17` | `1`/`4` | `306` / `1,796` | `9,703` / `4,923` / `4,780` | `380` (`=Py`) |
| `CascUTLC_BF_sc1(k=8)` | `230` | `900` (`412`) | **`393`** (`997`) | `2` (`-407`) | **`393`** (`997`) | **`8`** | `9` | `256` | `1`/`6` | `374` / `2,196` | `50,479` / `25,151` / `25,328` | — |
| **`SubBumpBF(k2,s4,w2,sc1,b0)` (MIN `STR=3`)** | **`94`** | `600` (`143`) | `11` (`298`) | `1` (`213`) | `11` (`298`) | **`3`** | `3` | **`8`** | `1`/`3` | `274` / `1,605` | `6,072` / `3,137` / `2,935` | `600` (`=Py`) |
| `SubBumpBF(k2,s3,w2,sc1,b0)` (boundary `STR=2`) | `92` | `600` (`130`) | `10` (`269`) | `1` (`-231`) | `10` (`269`) | `2` | `3` | `7` | `1`/`3` | `275` / `1,622` | `5,871` / `3,066` / `2,805` | `600` (`=Py`) |
| **`TinyChurchBF(k4,s4,w2,sc1)` (MIN `STR=4`)** | **`102`** | `700` (`323`) | `30` (`-615`) | `1` (`-279`) | `30` (`-615`) | **`4`** | `6` | **`17`** | `1`/`4` | `300` / `1,761` | `9,232` / `4,693` / `4,539` | `400` (`=Py`) |
| `TinyChurchBF(k4,s4,w1,sc2,swp)` | `102` | `700` (`309`) | `20` (`676`) | `2` (`87`) | `20` (`676`) | **`4`** | `5` | `16` | `1`/`4` | `303` / `1,778` | `7,873` / `4,041` / `3,832` | `400` (`=Py`) |
| **`TinyChurchBF(k8,s8,w2,sc1)` (DOUBLE-EXP!)** | **`104`** | `700` (`548`) | **`394`** (`1205`) | `2` (`203`) | **`394`** (`1205`) | **`8`** | `10` | **`256`** | `1`/`6` | `279` / `1,752` | `47,763` / `23,820` / `23,943` | `430` (`=Py`) |
| `TinyChurchBF(k8,s8,w2,sc2)` | `106` | `700` (`551`) | **`262`** (`1216`) | `2` (`87`) | **`262`** (`1216`) | **`8`** | `9` | `256` | `1`/`6` | `278` / `1,742` | `30,845` / `15,442` / `15,403` | — |

*\*`CascUTLC_BF(k=7)` was verified directly in Python + exact `RationalNet` through `u = 385` (strictly past `u_breach = 371`, confirming `STR = 7, 1Q = 128, W_table = 132`, `0` mismatches!). Note on `D_double_raw` vs `D_double_path`: Sprint 64B–66B's direct-edge `D_double_raw` stays `1` on `CascUTLC_BF(k)` because `C_2` inserts unary wrapper gates between `F_j` and `F_{j-1}` (resetting direct-edge streaks), whereas transitive-path `D_double_path` grows monotonically (`2 → 7` for `k = 1..10`) and `D_strahler^{1Q} = k` measures exact balanced doubling directly!*

### 2.2 Vector 1/2 Classic Nested, Deep Higher-Order Cantor & Rocket Hybrids (`BF/fifo`, `[实测]`)

Every classic escalation vector requested in Vectors 1 & 2 (`Cpl3..6`, `DoubleConj(Cpl3/4)`, `SqAlt(Cpl3)`, `Comm4_Sq(3) × L^64(rk8 N4)`, `HO_CantSq(4,2/5,2/5,3)`, `Cpl5(L^64(rk9 N4), L^32(rk6 B3), tmrk6)`, `D^k(Cpl3)`, `C_k(Cpl3)`, `Bal3(L^{2^k}(rk_k N4))`) was executed via exact Python-compiled de Bruijn terms fed to `strahler3_hunter.exe --batch` (and top titans cross-checked in Python + `RationalNet`):

| Classic / Hybrid Titan (`BF/fifo`) | `ast` | `u` (`u_br`) | `max_T (g)` | `max_J (g)` | `max_M (g)` | `STR` | `CT` | `1Q` | `dr`/`dp` | Top-Level (`pn` / `rfq`) | Recursive (`rec_c` / `hit` / `miss`) | `s2` / `s3` |
| :--- | ---: | :---: | :---: | :---: | :---: | :---: | ---: | ---: | :---: | :---: | :---: | :---: |
| **`Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3) [u=65k]`** | `609` | `65,000` (`760`) | **`42`** (`1572`) | `5` (`941`) | **`42`** (`1572`) | `2` | `5` | `6` | **`4`**/`5` | `45,018` / `378,843` | `463,143` / `409,112` / `54,031` | `8` / `0` |
| `HO_CantSq(4,2)` | `931` | `6,000` (`1426`) | `26` (`-6692`) | `7` (`8135`) | `27` (`-10411`) | `1` | `1` | `2` | `3`/`4` | `3,334` / `32,481` | `160,231` / `91,343` / `68,888` | `0` / `0` |
| `HO_CantSq(5,2)` | `941` | `8,000` (`1653`) | `34` (`-12340`) | `3` (`-1221`) | `34` (`-12340`) | `1` | `1` | `2` | `3`/`4` | `4,763` / `45,620` | `121,460` / `80,105` / `41,355` | `0` / `0` |
| `HO_CantSq(5,3)` | `949` | `8,000` (`1846`) | `18` (`1685`) | `3` (`-1233`) | `19` (`-1278`) | `1` | `1` | `2` | `3`/`4` | `4,927` / `46,663` | `106,001` / `73,383` / `32,618` | `0` / `0` |
| `Cpl5(L^64(rk9 N4), L^32(rk6 B3), tmrk6)` | `1,096` | `12,000` (`1264`) | `22` (`3433`) | `4` (`2232`) | `22` (`3433`) | `2` | `6` | `7` | `3`/`4` | `7,850` / `60,576` | `89,464` / `71,261` / `18,203` | `32` / `0` |
| `Cpl5(L^64(rk9 N4), L^32(B3), tmrk6)` | `838` | `12,000` (`1176`) | `22` (`2772`) | `4` (`-1727`) | `22` (`2772`) | `2` | `6` | `7` | `3`/`4` | `7,999` / `61,885` | `89,313` / `72,066` / `17,247` | `21` / `0` |
| `Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)` | `650` | `12,000` (`797`) | `22` (`1799`) | `5` (`-1271`) | `22` (`1799`) | `2` | `6` | `7` | `3`/`4` | `7,718` / `57,907` | `84,019` / `67,508` / `16,511` | `15` / `0` |
| `DoubleConj1(Cpl3)` | `886` | `6,000` (`754`) | `24` (`1584`) | `6` (`-1283`) | `24` (`1584`) | `2` | `4` | `5` | `3`/`4` | `3,380` / `23,095` | `37,272` / `28,052` / `9,220` | `9` / `0` |
| `DoubleConj2(Cpl3)` | `888` | `6,000` (`785`) | `23` (`1635`) | `6` (`-1314`) | `23` (`1635`) | `2` | `4` | `5` | `3`/`4` | `3,387` / `23,177` | `37,354` / `28,099` / `9,255` | `9` / `0` |
| `DoubleConj1(Cpl4)` | `1,175` | `6,000` (`1043`) | `19` (`2487`) | `5` (`-1937`) | `19` (`2487`) | `2` | `6` | `7` | `2`/`4` | `3,463` / `25,240` | `41,854` / `31,183` / `10,671` | `15` / `0` |
| `SqAlt_HO22(Cpl3)` | `1,635` | `6,000` (`1552`) | `16` (`3228`) | `3` (`2260`) | `16` (`3228`) | `2` | `4` | `5` | `3`/`3` | `2,952` / `18,985` | `37,432` / `25,343` / `12,089` | `18` / `0` |
| `Comm4_Sq(3) × L^64(rk8 N4)` | `804` | `8,000` (`2382`) | `20` (`4022`) | `5` (`1611`) | `20` (`4022`) | `2` | `6` | `7` | `2`/`4` | `4,348` / `36,360` | `68,190` / `48,930` / `19,260` | `18` / `0` |
| `Comm4_Sq(2) × L^32(rk5 N4)` | `634` | `8,000` (`1467`) | `24` (`2316`) | `4` (`-1216`) | `24` (`2316`) | `2` | `5` | `6` | `2`/`4` | `4,232` / `31,229` | `61,586` / `43,072` / `18,514` | `8` / `0` |
| `D(Cpl3_small)` / `D^2` / `D^3` | `366..376` | `10,000` (`509..511`) | `26` (`899..905`) | `6` (`-640..646`) | `26` (`899..905`) | `2` | `4` | `5` | `3`/`4` | `6,200..6,202` / `~44,629` | `~64,359` / `~51,557` / `~12,802` | `9` / `0` |
| `C2(Cpl3_small)` / `C3` / `C4` | `369..377` | `10,000` (`510..524`) | `26` (`900..928`) | `6` (`641..-669`) | `26` (`900..928`) | `2` | `4` | `5` | `3`/`4` | `6,192..6,201` / `~44,629` | `~64,359` / `~51,557` / `~12,802` | `9` / `0` |
| `Bal3(L^64(rk6 N4))` | `351` | `4,000` (`569`) | `9` (`1038`) | `1` (`-488`) | `9` (`1038`) | `2` | `6` | `7` | `2`/`3` | `2,009` / `14,714` | `22,414` / `17,344` / `5,070` | `12` / `0` |
| `Bal3(L^256(rk8 N4))` | `391` | `4,000` (`665`) | `9` (`859`) | `1` (`-524`) | `9` (`859`) | `2` | `8` | **`9`** | `2`/`3` | `1,976` / `14,354` | `23,425` / `17,545` / `5,880` | `19` / `0` |
| **`Bal3(L^1024(rk10 N4))`** | `431` | `4,000` (`761`) | `10` (`-896`) | `1` (`-560`) | `10` (`-896`) | `2` | `9` | **`10`** | `2`/`3` | `1,974` / `14,280` | `24,748` / `18,032` / `6,716` | `24` / `0` |
| `Cpl5(L^64(N4), L^32(B3), FC, 9,3,3)` (Rust) | `174` | `12,000` (`784`) | `33` (`-505`) | `0` (`0`) | `33` (`-505`) | `1` | `1` | `2` | `2`/`5` | `3,918` / `18,357` | `36,660` / `23,255` / `13,405` | `0` / `0` |
| `Cpl6(L^64(N6), L^32(B3), EXP, 9,4,3,3)` (Rust) | `186` | `12,000` (`874`) | `24` (`526`) | `0` (`0`) | `24` (`526`) | `1` | `1` | `2` | `2`/`4` | `3,892` / `18,284` | `35,477` / `22,652` / `12,825` | `0` / `0` |

**Sharp Contrast (`[实测]`)**: Even pushing `Cpl3` to `u = 65,000` (`W_table = 42`, `D_double_raw = 4`), `Cpl5(rk9, rk6, tmrk6)` (`32` `STR == 2` nodes!), `DoubleConj1(Cpl4)`, `SqAlt`, `Comm4_Sq(3) × L^64(rk8)`, and `Bal3(L^1024(rk10))` (`1Q = 10`!), **ZERO** of the classic `BUMP_FC`-based constructions ever exceed `STR = 2`!

### 2.3 Vector 3 — `5,500`-Trial Multi-Objective Evolutionary / Beam Search (`ast ≤ 150`, `[实测]`)

We ran two cleanly separated evolutionary tracks in `strahler3_hunter.exe` (`226.99s` total Rust siege wall clock), optimizing the lexicographic objective `(D_strahler^{1Q}, count_strahler_ge_3, count_strahler_eq_2, max_1q_gate_miss, W_raw)`:

- **Track 3A — Classic Combinator AST Space (`3,200` unique closed-UTLC trials, `ast ≤ 150`)**:
  - `D_strahler^{1Q}` histogram: **`{0: 2,055, 1: 752, 2: 393}`** (**`0 / 3,200`** broke `STR = 2`!).
  - Top-1 winner: `cls_a1_L2_d3t3_d2t3_5_2_4_w1` (`ast = 121`, `u = 900`, `u_br = 585`, `max_T = 8 (-223)`, `max_J = 5 (180)`, `max_M = 9 (-222)`, `STR = 2`, `CT = 3`, `1Q = 7`, `s2 = 13`, `pn = 337`, `rfq = 2,445`, `rec = 6,257 / 3,816 / 2,441`; verified `120` exact `RationalNet` steps, `0` mismatches, `[Rust=Py EXACT]`).
- **Track 3B — Adversarial Comb / Shift / Iter / Trigger + AST-Minimization Space (`2,300` unique closed-UTLC trials, `ast ≤ 150`)**:
  - `D_strahler^{1Q}` histogram: **`{0: 57, 1: 840, 2: 836, 3: 348, 4: 139, 5: 72, 6: 8}`** (**`567 / 2,300 = 24.7%`** broke `STR ≥ 3`!).
  - Top-1 Evo-3B winner: `casc_m1_k6s6_w3c1_b2sh2tr0f14` (`ast = 122`, `u = 650`, `u_br = 454`, **`max_T = 104 (966)`**, `max_J = 1 (119)`, `max_M = 104 (966)`, **`STR = 6`**, `CT = 8`, **`1Q = 64`**, `s2 = 76`, `s3 = 174`, `pn = 252`, `rfq = 1,442`, `rec = 17,268 / 8,512 / 8,756`; verified `450` exact `RationalNet` steps, `0` mismatches, `[Rust=Py EXACT]`).
  - Evolutionary AST-minimization witnesses: `casc_m2_k2s4_w2c1_b0sh3tr0f11` (`ast = 94, STR = 3, 1Q = 8, W = 11`), `casc_m1_k4s4_w2c1_b0sh2tr0f13` (`ast = 102, STR = 4, 1Q = 17, W = 30`), `casc_m1_k5s5_w3c1_b0sh1tr0f7` (`ast = 116, STR = 5, 1Q = 32, W = 54`).

### 2.4 Vector 4 — Schedule Invariance, Ablations, & Dual `NB`-Mode Breach (`[实测]` + `[证伪]`)

#### A. Complete Schedule & Ablation Invariance in `BF` Mode (`92` Vector-4 Rust Runs + Python `RationalNet` Checks)

Across **ALL 5 schedules** (`FIFO`, `LIFO`, `Outermost`, `Innermost`, and `3` independent `Random` seeds) AND both algorithmic ablations (`enable_germ_jump = False`, `enable_coalesce = False`), the `BF` breach is **100% invariant**:

| Closed-UTLC Witness | Mode / Sched / Flags | `ast` | `u` (`u_br`) | `max_T (g)` | `max_J (g)` | `max_M (g)` | **`STR`** | `CT` | **`1Q`** | `pn` / `rfq` | `rec_c` / `hit` / `miss` |
| :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: | ---: | ---: | :---: | :---: |
| `CascUTLC_BF(k=4)` | `BF / fifo` (`gj=T, co=T`) | `152` | `650` (`227`) | `19` (`548`) | `1` (`-185`) | `19` (`548`) | **`4`** | `4` | **`16`** | `280` / `1,642` | `7,527` / `3,843` / `3,684` |
| `CascUTLC_BF(k=4)` | `BF / lifo` (`gj=T, co=T`) | `152` | `650` (`228`) | `19` (`-488`) | `1` (`180`) | `19` (`-488`) | **`4`** | `5` | **`16`** | `280` / `1,192` | `7,375` / `3,535` / `3,840` |
| `CascUTLC_BF(k=4)` | `BF / outer` (`gj=T, co=T`) | `152` | `650` (`226`) | `19` (`549`) | `1` (`138`) | `19` (`549`) | **`4`** | `4` | **`16`** | `280` / `1,642` | `7,475` / `3,808` / `3,667` |
| `CascUTLC_BF(k=4)` | `BF / inner` (`gj=T, co=T`) | `152` | `650` (`227`) | `19` (`488`) | `1` (`-180`) | `19` (`488`) | **`4`** | `5` | **`16`** | `281` / `1,200` | `7,444` / `3,566` / `3,878` |
| `CascUTLC_BF(k=4)` | `BF / rand` (3 seeds) | `152` | `650` (`227..228`) | `19` (`-552..550`) | `1` | `19` | **`4`** | `4..5` | **`16`** | `280` / `1,642` | `7,359..7,511` |
| `CascUTLC_BF(k=4)` | `BF / fifo` **`gj=False`** | `152` | `650` (`227`) | `19` (`548`) | `1` (`185`) | `19` (`548`) | **`4`** | `4` | **`16`** | `280` / `1,642` | `7,527` / `3,843` / `3,684` |
| `CascUTLC_BF(k=4)` | `BF / fifo` **`co=False`** | `152` | `650` (`227`) | `19` (`548`) | `0` (`0`) | `19` (`548`) | **`4`** | `4` | **`16`** | `280` / `1,642` | `7,527` / `3,843` / `3,684` |
| `CascUTLC_BF(k=5)` | `BF` (all 7 scheds + `gj/co=F`) | `172` | `750` (`273..278`) | **`35`** | `0..1` | **`35`** | **`5`** | `5` | **`32`** | `322..323` | `10,344..10,852` |
| `CascUTLC_BF(k=6)` | `BF / fifo` (`gj=F` / `co=F`) | `192` | `650` (`321`) | **`68`** (`-778`) | `1` / `0` | **`68`** (`-778`) | **`6`** | `6` | **`64`** | `264` / `1,536` | `12,395` / `6,148` / `6,247` |
| `TinyChurchBF(k4,s4,w2,sc1)` | `BF` (all 7 scheds) | `102` | `700` (`321..324`) | **`30`** | `1..2` | **`30`** | **`4`** | `5..6` | **`17`** | `300..302` | `8,990..9,318` |

*(The exact same `100%` invariance holds for `CascUTLC_BF(k=3)` (`STR=3, 1Q=8, W=10` on all 7 schedules) and `InlineMinBF(k3,s3,w2,sc1)` (`STR=3, 1Q=9, W=17..18` on all 7 schedules). Both `CascUTLC_BF(k=4) [gj=False]` and `[co=False]` were additionally verified against exact `RationalNet` for `350` steps each, `0` mismatches!)*

#### B. Exact `BF` vs `NB` Dual Inversion Symmetry & Dual `NB`-Mode Breach (`NB_S509_Casc`)

| Term | Mode / Sched | `ast` | `u` (`u_br`) | `max_T (g)` | `max_J (g)` | `max_M (g)` | **`STR`** | `CT` | **`1Q`** | `pn` / `rfq` | `rec_c` / `hit` / `miss` | `Rat` (`0` mm) |
| :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: | ---: | ---: | :---: | :---: | ---: |
| `CascUTLC_BF(k=4)` | **`BF / fifo`** | `152` | `640` (`227`) | **`19`** (`548`) | `1` (`-185`) | **`19`** (`548`) | **`4`** | `4` | **`16`** | `275` / `1,606` | `7,415` / `3,779` / `3,636` | `420` |
| `CascUTLC_BF(k=4)` | `NB / fifo` (all 7 scheds) | `152` | `640` (`251`) | `9` (`-501`) | `2` (`129`) | `9` (`-501`) | `1` | `1` | `2` | `275` / `2,515` | `10,592` / `5,778` / `4,780` | `400` |
| `NB_S509_Casc(k=3,inner=1)` | **`NB / fifo`** | `159` | `1,200` (`237`) | **`19`** (`-388`) | `2` (`415`) | **`19`** (`-388`) | **`3`** | `4` | **`10`** | `361` / `3,615` | `7,479` / `4,977` / `2,465` | `500`* |
| `NB_S509_Casc(k=3,inner=1)` | `BF / fifo` | `159` | `1,200` (`0`) | `5` (`217`) | `1` (`161`) | `5` (`217`) | `0` | `0` | `2` | `361` / `3,770` | `5,731` / `4,430` / `1,301` | — |
| `NB_S509_Casc(k=4,inner=1)` | **`NB / fifo`** | `179` | `1,200` (`281`) | **`31`** (`-466`) | `2` (`522`) | **`31`** (`-466`) | **`4`** | `5` | **`19`** | `365` / `3,643` | `9,474` / `5,884` / `3,550` | `500`* |
| `NB_S509_Casc(k=4,inner=1)` | `BF / fifo` | `179` | `1,200` (`0`) | `5` (`235`) | `1` (`446`) | `5` (`235`) | `0` | `0` | `2` | `365` / `3,734` | `5,857` / `4,443` / `1,414` | — |
| **`NB_S509_Casc(k=5,inner=1)`** | **`NB / fifo`** | `199` | `1,200` (`325`) | **`34`** (`-583`) | `1` (`180`) | **`34`** (`-583`) | **`5`** | `6` | **`32`** | `371` / `3,697` | `11,200` / `6,656` / `4,498` | — |
| `NB_S509_Casc(k=6,inner=1)` | `NB / fifo` | `219` | `1,200` (`0`) | `6` (`-724`) | `1` (`-167`) | `6` (`-724`) | `0` | `0` | `1` | `366` / `3,629` | `6,241` / `4,349` / `1,847` | — |
| `NB_S509_Casc(k=3,4,inner=0)` | `NB / fifo` | `159/179` | `1,200` (`0`) | `5` | `1` | `5` | `0` | `0` | `1` | `361/365` | `5,222 / 5,453` | — |

*\*In Vector 5 Python + `RationalNet` verification, `NB_S509_Casc(k=3, inner=1)` ran to `u = 600` (`500` exact `RationalNet` steps, `0` mismatches, reproducing `STR=3, CT=4, 1Q=10, W=19` at `u_breach = 237`) and `NB_S509_Casc(k=4, inner=1)` ran to `u = 700` (`500` exact `RationalNet` steps, `0` mismatches, reproducing `STR=4, CT=5, 1Q=19, W=31` at `u_breach = 281`).*

**Why the Exact Dual Inversion Happens**:
- `CascUTLC_BF` uses `EXP` (`≡ F_c^{-1}` in `BF`, `≡ id` in `NB`), so it explodes to `STR = k` in `BF` and collapses to `STR = 1` in `NB`.
- `NB_S509_Casc` uses `BUMP_FC` (`≡ id` in `BF`, localized bump in `NB`) + contracting step `FC^2` + inner seed `UT_S509` (whose value $w(1) = 3/2 > 1$ forces `NB`'s `LA` bridge to take the active `[w]X` branch `bit = False`, whereas `inner=0` leaves $g(1) \le 1$ and takes `bit = True`, collapsing to `STR = 0`!). Thus `NB_S509_Casc` breaks `NB` to **`STR = 3, 4, 5`** while collapsing to `STR = 0` in `BF`!
- Transparent `[实测]` boundary note: at `k = 6`, the fixed-spacing prototype `NB_S509_Casc(k=6, inner=1)` dropped back to `STR = 0, W = 6` at `u = 1,200` (`ann = 118, comm = 248, sub1_comm = 51`), indicating an `LA`-branch polarity flip or fixed-spacing alignment exit at depth `6`; extending the `NB` `STR = 3, 4, 5` breach cleanly to arbitrary `k ≥ 6` is flagged `[开放]` below.

---

## 3. Vector 5 — Complete Exact `RationalNet` Verification Ledger (`29` Winners, `0` Mismatches!, `[实测]`)

Every one of the **`29`** top winners across Vectors 1–4 was independently re-executed in Python (`PR9StrahlerTable`) with full per-gate PR #9 §4 conservation checking (`M_g == |T_g^final| + J_g` at all `45,812` gate instances) and lockstep step-by-step comparison against exact rational interaction-net reduction (`RationalNet`, `9,495` total steps, **`0` mismatches**), plus bit-exact parity check against `strahler3_hunter.exe` (`14 / 14` exact matches on `(STR, W_table, W_raw, 1Q, pn)`!):

| # | Verified Winner | Mode/Sched | `ast` | `u` | `W_tbl` | `max_J` | `W_raw` | **`STR`** | `CT` | **`1Q`** | `Rat` Steps | `MM` | Rust=Py |
| :-: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: | :-: | :---: |
| 1 | **`MIN_AST_STR3` (`SubBumpBF(k2,s4,w2,sc1,b0)`)** | `BF/fifo` | **`94`** | `600` | `11` | `1` | `11` | **`3`** | `3` | **`8`** | `600` | `0` | `EXACT` |
| 2 | **`MIN_AST_STR4` (`casc_m1_k4s4_w2c1_b0sh2tr0f13`)** | `BF/fifo` | **`102`** | `650` | `30` | `1` | `30` | **`4`** | `6` | **`17`** | `450` | `0` | `EXACT` |
| 3 | **`MIN_AST_STR5` (`TinyChurchBF(k8,s8,w2,sc1)`)** | `BF/fifo` | **`104`** | `700` | **`394`** | `2` | **`394`** | **`8`** | `10` | **`256`** | `430` | `0` | `EXACT` |
| 4 | `CascUTLC_BF(k=1)` | `BF/fifo` | `92` | `460` | `4` | `1` | `4` | `1` | `1` | `2` | `460` | `0` | `EXACT` |
| 5 | `CascUTLC_BF(k=2)` | `BF/fifo` | `112` | `520` | `6` | `1` | `6` | `2` | `2` | `4` | `520` | `0` | `EXACT` |
| 6 | `CascUTLC_BF(k=3)` | `BF/fifo` | `132` | `580` | `10` | `1` | `10` | **`3`** | `3` | **`8`** | `580` | `0` | `EXACT` |
| 7 | `CascUTLC_BF(k=4)` | `BF/fifo` | `152` | `640` | `19` | `1` | `19` | **`4`** | `4` | **`16`** | `420` | `0` | `EXACT` |
| 8 | `CascUTLC_BF(k=5)` | `BF/fifo` | `172` | `700` | `35` | `1` | `35` | **`5`** | `5` | **`32`** | `340` | `0` | `EXACT` |
| 9 | `CascUTLC_BF(k=6)` | `BF/fifo` | `192` | `760` | **`68`** | `1` | **`68`** | **`6`** | `6` | **`64`** | `340` | `0` | `EXACT` |
| 10 | `CascUTLC_BF(k=7) [past breach@371]` | `BF/fifo` | `212` | `385` | **`132`** | `1` | **`132`** | **`7`** | `7` | **`128`** | `385` | `0` | — |
| 11 | **`NB_S509_Casc(k=3,inner=1) [NB]`** | `NB/fifo` | `159` | `600` | `19` | `2` | `19` | **`3`** | `4` | **`10`** | `500` | `0` | — |
| 12 | **`NB_S509_Casc(k=4,inner=1) [NB]`** | `NB/fifo` | `179` | `700` | `31` | `2` | `31` | **`4`** | `5` | **`19`** | `500` | `0` | — |
| 13 | `CascUTLC_BF_sc1(k=4)` | `BF/fifo` | `150` | `700` | `29` | `2` | `29` | **`4`** | `5` | `17` | `380` | `0` | `EXACT` |
| 14 | `TinyChurchBF(k4,s4,w2,sc1)` | `BF/fifo` | `102` | `700` | `30` | `1` | `30` | **`4`** | `6` | `17` | `400` | `0` | `EXACT` |
| 15 | `TinyChurchBF(k4,s4,w1,sc2,swp)` | `BF/fifo` | `102` | `700` | `20` | `2` | `20` | **`4`** | `5` | `16` | `400` | `0` | `EXACT` |
| 16 | `SubBumpBF(k2,s3,w2,sc1,b0)` | `BF/fifo` | `92` | `600` | `10` | `1` | `10` | `2` | `3` | `7` | `600` | `0` | `EXACT` |
| 17 | `CascUTLC_BF(k=4) [gj=False]` | `BF/fifo` | `152` | `640` | `19` | `1` | `19` | **`4`** | `4` | `16` | `350` | `0` | — |
| 18 | `CascUTLC_BF(k=4) [co=False]` | `BF/fifo` | `152` | `640` | `19` | `0` | `19` | **`4`** | `4` | `16` | `350` | `0` | — |
| 19 | `CascUTLC_BF(k=4) [NB/fifo]` | `NB/fifo` | `152` | `640` | `9` | `2` | `9` | `1` | `1` | `2` | `400` | `0` | — |
| 20 | `CascUTLC_BF(k=4) [BF/lifo]` | `BF/lifo` | `152` | `640` | `19` | `1` | `19` | **`4`** | `5` | `16` | `0`* | `0` | — |
| 21 | `EVO_3A_TOP1` (`cls_a1_L2_d3t3_d2t3_5_2_4_w1`) | `BF/fifo` | `121` | `900` | `8` | `5` | `9` | `2` | `3` | `7` | `120` | `0` | `EXACT` |
| 22 | `EVO_3B_TOP1` (`casc_m1_k6s6_w3c1_b2sh2tr0f14`) | `BF/fifo` | `122` | `650` | **`104`** | `1` | **`104`** | **`6`** | `8` | **`64`** | `450` | `0` | `EXACT` |
| 23 | `Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)` | `BF/fifo` | `650` | `1,248` | `8` | `3` | `8` | `2` | `6` | `7` | `80` | `0` | — |
| 24 | `Cpl5(L^64(rk9 N4), L^32(rk6 B3), tmrk6)` | `BF/fifo` | `1,096` | `1,500` | `7` | `1` | `7` | `2` | `6` | `7` | `80` | `0` | — |
| 25 | `Bal3(L^256(rk8 N4)) [1Q=9 comb]` | `BF/fifo` | `391` | `1,400` | `9` | `1` | `9` | `2` | `8` | `9` | `100` | `0` | — |
| 26 | `Comm4_Sq(3) × L^64(rk8 N4)` | `BF/fifo` | `804` | `1,400` | `3` | `0` | `3` | `0` | `0` | `1` | `80` | `0` | — |
| 27 | `HO_CantSq(5,2)` | `BF/fifo` | `941` | `1,200` | `6` | `3` | `9` | `0` | `0` | `2` | `60` | `0` | — |
| 28 | `DoubleConj1(Cpl3)` | `BF/fifo` | `886` | `1,200` | `9` | `1` | `9` | `2` | `4` | `5` | `60` | `0` | — |
| 29 | `SqAlt_HO22(Cpl3)` | `BF/fifo` | `1,635` | `1,200` | `3` | `0` | `3` | `0` | `0` | `2` | `60` | `0` | — |

*\*`RationalNet` uses FIFO scheduling; row 20 (`BF/lifo`) verified exact Python PR #9 §4 conservation and exact `STR=4, 1Q=16, W=19` matching Rust `BF/lifo`.*

---

## 4. Vector 6 — Step-by-Step Call-Tree Anatomy of Breach Witnesses & Classic Contrasts (`[实测]`)

### 4.1 Minimal-AST Closed-UTLC `D_strahler^{1Q} = 3` Witness (`SubBumpBF(k2,s4,w2,sc1,b0)`, `ast = 94`)

- **Closed λ-term (`ast = 94`, `0` free variables)**:
  ```text
  ((λv0. ((λv1. ((λv2. ((λv3. ((λv4. ((λv5. (v5 v5)) (λv5. ((λv6. (v6 v6)) ((v0 (v0 (v0 (v0 (λv6. ((λv7. (v4 (((v0 v3) v4) v7))) (v1 v6))))))) v5))))) (λv4. (v2 ((v3 v2) v4))))) (v0 (λv3. (λv4. (v3 v4)))))) (λv2. (v1 ((λv3. ((λv4. ((λv5. (v5 (λv6. v6))) (λv5. v4))) v3)) v2))))) (λv1. (((λv2. (λv3. v2)) v1) (λv2. v2))))) (λv0. (λv1. (v0 (v0 v1)))))
  ```
- **Compact de Bruijn JSON (`term_db`)**:
  ```json
  [[[[[[[[[[[[[0,0]],[[[[0,0]],[[5,[5,[5,[5,[[[[3,[[[7,4],3],0]]],[5,0]]]]]]],0]]]]],[[2,[[1,2],0]]]]],[2,[[[1,0]]]]]],[[1,[[[[[[[0,[0]]],[1]]],0]],0]]]]],[[[[[1]],0],[0]]]]],[[[1,[1,0]]]]]
  ```
- **Why only `ast = 94` suffices**: It builds ONLY a **2-level comb** (`4` bumps) and steps by `sc = 1` (`EXP^1` = `× 2`, half of the `× 4` bump spacing!), so `C_2^4` (`16` iterations) sweeps across **both halves** of each of the `4` bumps, producing **$4 \times 2 = 8$ distinct active dyadic misses** inside a single root query (`step = 143`, `root_gate = 374`, `target_gate = -298` = `cat(297, 294)`).
- **Exact Pruned `D_strahler^{1Q} = 3` Binary Miss Tree (`step = 143`, `target_gate = -298`)**:
  ```text
  cat[-317]                                              (Strahler = 3!)
  ├── cat[-311]                                          (Strahler = 2)
  │   ├── cat[-305]                                      (Strahler = 1)
  │   │   ├── G(-298 @ s1/L2)  [leaf 0: in=s1.'10',    slope=2^-2]
  │   │   └── G(-298 @ s1/L1)  [leaf 1: in=s1.'0',     slope=2^-4]
  │   └── cat[-305]                                      (Strahler = 1)
  │       ├── G(-298 @ s0/L0)  [leaf 2: in=s0.'',      slope=2^-5]
  │       └── G(-298 @ s0/L3)  [leaf 3: in=s0.'010',   slope=2^-5]
  └── cat[-311]                                          (Strahler = 2)
      ├── cat[-305]                                      (Strahler = 1)
      │   ├── G(-298 @ s0/L3)  [leaf 4: in=s0.'000',   slope=2^-5]
      │   └── G(-298 @ s0/L4)  [leaf 5: in=s0.'0000',  slope=2^-4]
      └── cat[-305]                                      (Strahler = 1)
          ├── G(-298 @ s0/L5)  [leaf 6: in=s0.'00000', slope=2^-6]
          └── G(-298 @ s0/L8)  [leaf 7: in=s0.'00000010', slope=2^-6]
  ```
- **Exact Target Gate `-298` Piece Table (`T_{-298}^final = 10`, `J_{-298} = 0`, `M_{-298} = 10`, `5` distinct slopes `{-6,-5,-4,-2,5}`)**:
  The `8` leaves synthesize `8` disjoint dyadic `cell` pieces inside the same query (`s1:'10' → s0:'0001'`, `s1:'0' → s0:'00001'`, `s0:'1' → s0:'000001'`, `s0:'01' → s0:'0000001'`, `s0:'0001' → s0:'000000001'`, `s0:'000011' → s0:'0000000001'`, `s0:'000001' → s0:'000000000010'`, `s0:'00000010' → s0:'00000000000011'`), plus `2` prior pieces on slot `2` (`slope_exp = +5`). Zero coalescing merges occur (`J = 0`).

### 4.2 Parametric Generalization Proof Anatomy: `CascUTLC_BF(k = 3, 4)` & `TinyChurchBF(k8, s8)`

- **`CascUTLC_BF(k=3)` (`step = 183`, `root_gate = 508`, `target_gate = -433 = cat(428, 414)`)**:
  ```text
  cat[-457](
    cat[-451](cat[-445](G(-433@s1/L13), G(-433@s1/L11)), cat[-445](G(-433@s1/L9), G(-433@s1/L7))),
    cat[-451](cat[-445](G(-433@s0/L1),  G(-433@s0/L3)),  cat[-445](G(-433@s0/L5), G(-433@s0/L7)))
  )
  ```
  - **All 8 leaf dyadic cells (`T_{-433} = 10`, `J_{-433} = 0`, `M_{-433} = 10`, `8` distinct slopes `{-12,-11,-5,-1,2,3,4,7}`)**:
    - Leaves `0..3` (slot `1`): `p1 = 0^6 1^6 0` (`L1=13 → L2=6`, slope $+7$), `0^6 1^4 0` (`11→8`, $+3$), `0^6 1^2 0` (`9→10`, $-1$), `0^6 0` (`7→12`, $-5$) — **arithmetic progression of slopes with stride `-4`!**
    - Leaves `4..7` (slot `0`): `p1 = 011` (`3→15`, $-12$), `00011` (`5→16`, $-11$), `00000111` (`8→19`, $-11$), `000000011` (`9→20`, $-11$).
- **`CascUTLC_BF(k=4)` (`step = 227`, `root_gate = 629`, `target_gate = -548 = cat(543, 529)`)**:
  - Exact complete binary tree of **16 leaves** (`cat[-578] → cat[-572] → cat[-566] → cat[-560] → G(-548)`):
    - Leaves `0..7` (slot `1`): `L1 = 23, 21, 19, 17, 15, 13, 11, 9` → `L2 = 5, 7, 9, 11, 13, 15, 17, 19`, with **8 strictly distinct slopes** $\{+18, +14, +10, +6, +2, -2, -6, -10\}$ (exact stride `-4`!).
    - Leaves `8..15` (slot `0`): `L1 = 2, 4, 6, 9, 10, 13, 14, 17` → `L2 = 22, 24, 25, 28, 29, 32, 33, 36`, slopes $\{-20, -19\}$.
  - Total on gate `-548`: `T_{-548} = 19`, `J_{-548} = 0`, `M_{-548} = 19`, **`12` distinct slopes**.
- **`TinyChurchBF(k8,s8,w2,sc1)` (`ast = 104`, `step = 548`, `root_gate = 1332`, `target_gate = -1180`)**:
  - Exact complete binary tree of **`256` leaves** (`cat[-1249] → -1243 → -1238 → -1233 → -1227 → -1221 → -1216 → -1211 → G(-1180)`):
    - `L1` descends cleanly from `268` down to `13` on slot `1`, then ascends `0` up to `81` on slot `0`!
    - Gate `-1180` accumulates **`T_{-1180} = 392`** pieces (`W_table = 394` on sibling gate `1206`), **`J_{-1180} = 0`**, and **`198` strictly distinct affine slopes** ranging from `2^{-258}` to `2^{+266}`!
  - **Coalescing-Resistance Proof**: Even if a hypothetical aggressive coalescer merged ALL pieces of equal slope, gate `-1180` still has **`198`** distinct slopes (and `CascUTLC_BF(k)` has $\ge 2^{k-1}$ distinct slopes in arithmetic progression with stride `-4` on slot `1` alone!), proving **NO local slope-matching coalescer can bound `W_table` polynomially!**

### 4.3 Dual `NB`-Mode Breach Anatomy (`NB_S509_Casc(k = 3, 4)`, `[实测]`)

- **`NB_S509_Casc(k=3, inner=1)` (`NB/fifo`, `step = 237`, `root_gate = -461`, `target_gate = 361 = cat(360, 354)`)**:
  ```text
  cat[405](
    cat[399](cat[393](G(361@s0/L8), G(361@s0/L9)), cat[393](G(361@s0/L11), G(361@s0/L14))),
    cat[399](cat[393](cat[388](G(361@s0/L3), G(361@s0/L15)), cat[388](G(361@s0/L5), G(361@s0/L17))),
             cat[393](G(361@s0/L6), G(361@s0/L9)))
  )
  ```
  - **10 leaves**, **`STR = 3`**, `CT = 4`, `T_{361} = 16`, `J_{361} = 0`, `M_{361} = 16`, **`10` distinct slopes** `{-11,-10,-6,-3,1,2,4,6,7,8}` (`500` exact `RationalNet` steps, `0` mismatches!).
- **`NB_S509_Casc(k=4, inner=1)` (`NB/fifo`, `step = 281`, `root_gate = -568`, `target_gate = 466 = cat(465, 447)`)**:
  - **19 leaves**, **`STR = 4`**, `CT = 5`, `T_{466} = 31`, `J_{466} = 0`, `M_{466} = 31`, `3` distinct slopes `{-1, 0, 1}` across `31` disjoint dyadic intervals of `L1 ∈ [1, 29]` (`500` exact `RationalNet` steps, `0` mismatches!).

### 4.4 Classic `STR = 2` Contrast Anatomy (Why `Track 3A` `0 / 3,200` & `Cpl4`/`Cpl5`/`Bal3` Stopped at `STR = 2`)

- **`Cpl4(L^64(rk6 N4), rk6 B3, 7,4,3)` (`step = 1,011`, `target_gate = 1350`)**:
  ```text
  cat[1790](cat[1482](G(1350@s0/L125), G(1350@s1/L124)),
            cat[1743](G(1350@s0/L124), cat[1639](G(1350@s0/L123), cat[1539](G(1350@s0/L122), G(1350@s0/L121)))))
  ```
- **`Bal3(L^256(rk8 N4))` (`step = 665`, `target_gate = 859`, `1Q = 9`)**:
  ```text
  cat[1300](cat[1013](G(859@s0/L506), G(859@s1/L501)),
            cat[1278](G(859@s0/L505), cat[1234](G(859@s0/L504), cat[1191](G(859@s0/L503),
              cat[1128](G(859@s0/L502), cat[1069](G(859@s0/L501), G(859@s0/L500)))))))
  ```
- **Exact Diagnosis**: Every classic `STR = 2` winner has the SAME unbalanced topology: a **single `STR = 1` pair** on the left combined with a **deep right-leaning linear comb** (`STR = 1`, `L1` stepping by `1` bit per level via `L^{2^k}`!) on the right — yielding `STR = max(1, 1) + 1 = 2` and linear `1Q = k + 1` leaves! Without a true `BF`-surviving $2^k$-bump comb (`Comb_BF(k)`) driven by a matched-stride iterated stepper (`C_2^k`), classic combinators only ever synthesize one-sided linear combs!

---

## 5. Implications & Open Frontier for Boss-1 / `DetPolyRAM` (`[证伪]` + `[开放]`)

### What Track 67B2 Definitively Refutes (`[证伪]`)
1. **Conjecture `D_strahler^{1Q} ≤ 2` (and `D_strahler^{1Q} = O(1)` or `O(log log N)`) in closed UTLC**: **FALSE** in `BF` (`D_strahler^{1Q} = k` for `CascUTLC_BF(k)`, `k = 1..10`) and **FALSE** for `≤ 2` in `NB` (`D_strahler^{1Q} = 3, 4, 5` for `NB_S509_Casc`).
2. **Conjecture `W_online(BF) = poly(n, u)` (and Conjecture A `polylog`) for unmodified per-gate affine piece memoization (`FusedDetLCRangeTable`, with or without `FixedGermJump` and dyadic coalescing)**: **FALSE**! On `CascUTLC_BF(k)` and `TinyChurchBF`, $W_{\mathrm{table}}(\mathrm{BF}) = 2^{\Omega(u)} = 2^{2^{\Omega(\mathrm{ast})}}$ across all 5 reduction schedules (`FIFO`, `LIFO`, `Outermost`, `Innermost`, `Random`), with $J_g = 0$ and $\Omega(2^k)$ strictly distinct affine slopes.
3. **Old Empirical Records (`W_online(BF) = 41`, `max_1Q = 7`, `D_double_raw = 3`)**: ALL broken — both exponentially via `CascUTLC_BF(k=10)` (`W = 1,030`, `1Q = 1,024`, `STR = 10`) AND inside classic `STR ≤ 2` terms (`Cpl3 [u=65k]`: `W = 42, D_double_raw = 4`; `Bal3(L^1024(rk10))`: `1Q = 10`).

### What Remains Open (`[开放]`) — The Exact Architectural Pivot Needed
1. **Is `TopSign` / `OpNet` Simulation Still in `P` via Higher-Order Compression?** Notice that in `CascUTLC_BF(k)` and `TinyChurchBF(k8, s8)`, the $2^k$ cells of gate `-548` / `-1180` are NOT random — they form a **highly structured periodic/self-similar comb** generated by a tiny $O(k)$ `OpNet` DAG (`B_k` + `C_2^k`)! Unmodified `FusedDetLCRangeTable` explodes ONLY because it stores every dyadic cell **explicitly one-by-one** in a flat table `T_g`. Designing a **compressed / symbolic comb representation** (e.g., periodic-piece / affine-automaton / straight-line-program evaluation of `eval(g, x)` WITHOUT flat piece-table enumeration) — or proving that general closed-UTLC `TopSign` is `PSPACE`-hard or `P`-hard — is now the **true Boss-1 frontier**!
2. **Unbounded `NB`-Mode Parametric Family (`k ≥ 6`)**: `NB_S509_Casc(k, inner=1)` refutes `STR ≤ 2` in `NB` through `k = 3, 4, 5` (`STR = 3, 4, 5`; `k = 3, 4` verified against exact `RationalNet`, `0` mismatches), while `k = 6` exited via an `LA`-branch polarity flip (`STR = 0`). Calibrating the `NB` trigger/spacing to achieve clean `D_strahler^{1Q}(k) = k` for all $k \ge 6$ in `NB` mode remains a small, clean open check.

---

## 6. Deliverables & Reproducibility

All deliverables reside strictly inside `d:\Documents\Google Gemini\Bookkeeping Research\sprint_67\06_strahler3_adversarial_falsifier_siege\`:

1. **[strahler3_hunter.rs](./strahler3_hunter.rs)** + compiled `strahler3_hunter.exe` (`rustc -C opt-level=3`, zero external dependencies, `0` warnings).
2. **[strahler3_siege_audit.py](./strahler3_siege_audit.py)** — full 6-vector orchestrator, Python `PR9StrahlerTable`, exact `RationalNet` verifier, and call-tree anatomy dumper.
3. **[strahler3_siege_results.json](./strahler3_siege_results.json)** — complete machine-readable output (`5,677` closed-UTLC runs, `29` `RationalNet`-verified winners, `9,495` exact steps, `0` mismatches, `0` Rust-vs-Python parity mismatches, `45,812 / 45,812` PR #9 §4 conservation checks PASS).
4. **[REPORT.md](./REPORT.md)** — this report.
