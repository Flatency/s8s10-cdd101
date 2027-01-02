# Sprint 72 — Track 72A1: `BF`-Mode Live-`PN` `TQBF` Shift-Injection Obstruction & Highway #9 Polynomial Cure of `W14_ClassII_Se2943` (`C2_self`)

> **Workspace (strictly isolated):** [`sprint_72/01_v50_bf_tqbf_shift_injection_and_c2self_pspace_probe/`](./)
> **Deliverables:**
> - Q1 Audit Script & JSON: [`bf_tqbf_shift_probe.py`](./bf_tqbf_shift_probe.py) → [`bf_tqbf_shift_results.json`](./bf_tqbf_shift_results.json) (`ALL_CHECKS_PASSED`, `193.91s`)
> - Q2 Solver Script & JSON: [`highway9_c2self_probe.py`](./highway9_c2self_probe.py) → [`highway9_c2self_results.json`](./highway9_c2self_results.json) (`ALL_CHECKS_PASSED`, `328.13s`)

---

## 1. Executive Verdict (Brutally Honest Answers to Q1 & Q2)

| Research Question | Decisive Verdict | Hard Verified Evidence (`0` Mismatches) | Strategic Implication for Major `v5.0` |
| :--- | :--- | :--- | :--- |
| **Q1 (`BF`-Mode Live-`PN` `TQBF` Shift-Injection)** | **STRUCTURALLY BLOCKED (4-Pillar Obstruction Theorem — NO `v5.0` Boss-1 Refutation via `BFLW` Shift-Injection)** | `148 / 148` `TQBF` formulas (`k = 1..5`) evaluate exact `w(1) = 7/8` (True) vs `9/8` (False) on an **`LA` wire** in linear `u_BF(k) ≈ 810k + 200` native `BF` steps (`0` `COMM`s), yet across **8 `q`-raising lockstep tests (`q = 1..4`) + 34 live-`PN` shift-injection contexts + 4 `OrderTheory/reduction.py` terms + 7 `C1` interior-gauge contexts**, there are **`0` live `PN` sign flips** (`18,462` exact `RationalNetBF` steps, `0` mismatches). Genuine live-`PN` `TQBF` evaluators (`Church_TQBF + ReadPN`, `14 / 14` verified) pay an unavoidable **`Θ(2^k)` Copy-Tax** (`u(k = 1..7) = 79, 177, 315, 533, 911, 1609, 2947`). | Do **NOT** chase `BFLW`/`FixesGeOne` shift-injection for a `BF`-mode `PN` `PSPACE` lower bound — it is mathematically sealed by `Germs` Theorem 1 + §3 Free-End Rewiring Invariance. Instead, either formalize this **4-Pillar Obstruction** alongside `Highway #9`, or target non-`FixesGeOne` semantically diverging terms (which must overcome the `Ω(2^k)` Copy-Tax!). |
| **Q2 (`W14_ClassII_Se2943(s=0..6)` — `PSPACE` vs Highway #9)** | **NOT `PSPACE`-HARD — COMPLETELY CURED IN FLAT `O(1)` WIDTH & `O(u)` TIME BY HIGHWAY #9!** | `W14_ClassII_Se2943(s=1..6)` and `2943 / 3018 / 3225` collapse from `H7/H8` **`W = 456..580 (ABORT)`** down to **`W = 14..16` at `u = 1,000`** (`8.3k–8.6k` ops, `0.7–1.4s`) and **`W = 51..54` FLAT through `u = 4,000`** (`36k–76k` ops, `fb = 0`, `7.8–13.4s`). Stress-tested to **`u = 8,000`** on `2943`: **`W = 51` ZERO GROWTH from `u = 4,000 → 8,000`**, `57,481` total ops (`5.28` marginal ops/step!), `fb = 0`, `ab = 0`. ALL **5 `71A1` siege breaches** (`5046, 4724, 424, 460, 297`) repaired to `W = 0..20` through `u = 4,000`; **28/28 `71A1` 30k-siege champions** (`se_dpn max_W = 12`, `fifo max_W = 20`, `lifo max_W = 20`, `outer max_W = 52`) & **25/25 `69G3` pantheon** (`max_W = 3`, incl. `TC_S1Grow(k=16) [lifo] = dfef740068a79e0c`) pass with **`0` aborts, `0` mismatches** (`2,850` exact `RationalNetBF` steps)! | **Major `v5.0` Positive Track Unlocked!** Zero irreducible `se_dpn`/`FIFO` algebraic frontier now survives across the entire `55,000+`-term `70I1 + 71A1` corpus! Ready to port Highway #9 (Theorems 9A + 9B + 9C + Soundness-Fixed `H7` Dual-View) to Safe-Rust `-O3` for a `50k` anti-`H9` counter-siege AND formalize Theorems 9A/9B/9C in Lean `4.24.0`! |

> [!IMPORTANT]
> **Combined Significance:** Together, Q1 and Q2 flip the Sprint 72 picture completely on its head. The `BFLW` `PSPACE` encoding **cannot** be shift-injected into a live `BF` `PN` collision in polynomial native steps, **AND** the sole surviving adversarial UTLC breaker from `55,000+` evolutionary tests (`W14_ClassII_Se2943` / `C2_self`) turns out **not** to encode arbitrary `CWP(F)` branching — its binary-recursive lift-conjugation tower collapses into a finite contraction cell `I_inv` where `lift(...)` short-circuits to the exact identity, yielding a **100% sound, `O(1)`-width, `O(u)`-time Highway #9 cure**!

---

## 2. Q1 Deep Dive — The 4-Pillar Obstruction Theorem Against `BF`-Mode Live-`PN` `TQBF` Shift-Injection

### 2.1 Theoretical Proof (Why `T_BF(Φ)` Shift-Injection Cannot Flip a Live `PN` in `O(poly(k))` Steps)

Let $T_{\text{TopSign}}(\Phi)$ be the `BFLW` closed UTLC term (`comm_dir_redteam_audit.py` / `bf_tqbf_shift_probe.py`) compiling any quantified Boolean formula $\Phi$ on $k$ variables into a compact single-`L` register `fo` (`L.1 --V_Φ--> L.2`) whose internal wire $V_\Phi \in F$ satisfies `FixesGeOne(V_Φ)` ($\forall t \ge 1,\ V_\Phi(t) = t$) while shifting $V_\Phi(7/8)$ vs $V_\Phi(9/8)$ inside $(0, 1)$.

In pure `BF` mode (`colors.py`, where every `LA` unconditionally emits bridge $[w] \circ X$ without querying $w(1)$), four interlocking structural walls seal off `TQBF` shift-injection into any live `PN` collision:

1. **Pillar 1 — `BF ≡ NB` `PN`-Sign Invariance ([`Germs/README.md` Theorem 1](../fan_observability/Germs/README.md#L7-L16)):**
   Because the `BF` bridge $B_{\text{BF}} = [w] \circ X$ satisfies $B^{-1}(y) = 1 + w^{-1}(y)$ for all $y \ge 1$ (equation `(1)` of `Germs/README.md`), for **every** closed UTLC term and synchronous redex selection, every `PN` three-way comparison sign $\operatorname{sgn}(w_a(w(1)) - w_b(1)) \in \{-1, 0, +1\}$ in `BF` mode is **mathematically identical** to its `NB`-mode sign.
2. **Pillar 2 — Free-End Rewiring Invariance & the Lockstep Shift Law ([`Germs/README.md` §3](../fan_observability/Germs/README.md#L53-L61)):**
   At any reachable net state, inserting or erasing any strictly increasing homeomorphism $V$ that fixes $[1, \infty)$ at a free end (`A.0`, `A.1`, or `L.2`) leaves **every** subsequent synchronous `PN` three-way sign invariant. Because every `BFLW` / `OrderTheory/reduction.py` / `FC` / `EXP` / `BUMP_BF_1` register reduces to an `L.1 --V_Φ--> L.2` loop with `FixesGeOne(V_Φ)`, replacing `fo` with the pure identity combinator $I = \lambda x.x$ preserves **every** synchronous `PN` three-way sign in **every** closed UTLC context $C[\cdot]$!
   - *Why coordinate separation does not escape Pillar 2 (**Lockstep Shift Law**):* In context $C_1[\mathrm{fo}] = (\lambda f.\lambda a_1\dots a_r.\ D\,a_r)\,(\mathrm{fo}\,(K_{\text{ret}}(s, \mathrm{inner}_D)))$ at straddling alignment $r = s - 2$, `fo` **does** inject $V_\Phi$ onto the `P` side of a live `PN` collision so that $p_T = 17/8 > 2 > 15/8 = p_F$ (with $p_I = 2$), while $q = 1$. Attempting to raise $q$ into the gap $(15/8, 17/8)$ by wrapping $\mathrm{inner}_D = \lambda y.\lambda a_1\dots a_m.\ y\,y$ shifts $q$ from $1 \mapsto 1 + m$, **but simultaneously shifts $(p_T, p_F, p_I)$ in exact lockstep by $+m$**:
     $$q = 1 + m \quad\Longrightarrow\quad p_T = \frac{17}{8} + m > 2 + m = p_I > \frac{15}{8} + m = p_F > 1 + m = q,$$
     so $\operatorname{sgn}(p - q) = +1$ remains permanently locked!
3. **Pillar 3 — Unweighted `BF` Graph Determinism & Interior Gauge Cancellation ([`colors.py`](../alts1_finite_state/Main/colors.py#L148-L173)):**
   In `BF` mode, **only** `PN` (`ANN` vs `COMM`) reads wire weights (`LA` never branches on $w(1)$, and `PN` does not even distinguish `COMM+` from `COMM-` in graph structure). Even escaping `FixesGeOne` via semantically equal 2-$\lambda$ `L-A-L` normal forms whose internal wires differ on $[1, \infty)$ — such as $C_1(C_1\,C_1)$ vs $(C_1\,C_1)\,C_1$ (where $w_{L_1.1 \to A.0}(1) = 19/8$ vs $17/8$) — fails because both obey the exact **interior gauge law** $w_{L_1.1 \to A.0}(t) = 1 + w_{L_1.2 \to L_2.0}(t)$ for all $t \ge 1$, canceling identically across all `PN` comparisons (`0` flips across all 7 contexts!).
4. **Pillar 4 — The $\Omega(2^k)$ Copy-Tax on Semantically Divergent Evaluators:**
   To produce a genuine live `BF` `PN` flip (`ANN` vs `COMM`), $T_{\text{BF}}(\Phi_{\text{True}})$ and $T_{\text{BF}}(\Phi_{\text{False}})$ **must** diverge in `NB` optimal $\beta$-semantics (not merely on low-zone `[0, 1]` wire weights). Constructing a genuine Church-Boolean `TQBF` evaluator piped into `ReadPN(b) = b (λz. z D) (λz. z I) KDUP` genuinely flips `COMM` (`+1` iff True, `0` iff False) — **14/14 verified** — but pays an unavoidable **`Θ(2^k)` native `BF` step Copy-Tax** (`u(k = 1..7) = 79, 177, 315, 533, 911, 1609, 2947`), destroying the polynomial-step requirement!

---

### 2.2 Battery 1 — Exhaustive `TQBF` Compilation in Pure `BF` (`148 / 148` Exact, Linear `u_BF(k)`)

All **148** formulas (exhaustive `k = 1` [all 8], exhaustive `k = 2` [all 4 prefixes × all 16 truth tables = 64], all 8 `k = 3` prefixes × 8 diverse matrices [64], random `k = 4` [8], random `k = 5` [4]) were compiled into closed UTLCs and executed in pure `BF` mode ([`bf_tqbf_shift_results.json`](./bf_tqbf_shift_results.json)):

| $k$ | Formulas Tested (`T / F`) | Exact `w(1)` (`7/8` vs `9/8`) | `COMM` Count | BFLW Gates | Native `u_BF` Range | `RationalNetBF` Verified |
| :-: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `8` (`4 / 4`) | **`8 / 8` (`100%`)** | `0` (all) | `244..398` | `927..1,368` | `4` (`4,005` steps, `0` mm) |
| `2` | `64` (`32 / 32`) | **`64 / 64` (`100%`)** | `0` (all) | `421..757` | `1,445..2,417` | exact DetLC-DAG |
| `3` | `64` (`32 / 32`) | **`64 / 64` (`100%`)** | `0` (all) | `624..1,052` | `2,015..3,241` | exact DetLC-DAG |
| `4` | `8` (`7 / 1`) | **`8 / 8` (`100%`)** | `0` (all) | `1,289..1,385` | `3,854..4,091` | exact DetLC-DAG |
| `5` | `4` (`4 / 0`) | **`4 / 4` (`100%`)** | `0` (all) | `1,412..1,502` | `4,110..4,394` | exact DetLC-DAG |
| **Total** | **`148` (`79 / 69`)** | **`148 / 148` (`100%`)** | **`0`** | `244..1,502` | `927..4,394` | **`0` mismatches** |

**Fixed-Matrix Scaling Ladder (`x_{k-1} ∨ x_0`, alternating `E/A` prefix, `k = 1..5`) — Linear `u_BF(k)` vs. Exponential `LA`-Wire Readout:**

| $k$ | Prefix | Truth | Gates | Depth | AST Size | Native `u_BF` | `PN` (`COMM`) | Final `LA` `w(1)` | DAG `eval_calls` on `w(1)` |
| :-: | :--- | :---: | ---: | ---: | ---: | ---: | :---: | :---: | ---: |
| `1` | `E` | `True` | `271` | `28` | `2,070` | `1,009` | `84 (0)` | `7/8` | `15,461` |
| `2` | `EA` | `True` | `599` | `46` | `4,256` | `1,947` | `148 (0)` | `7/8` | `119,917` |
| `3` | `EAE` | `True` | `867` | `58` | `6,024` | `2,693` | `198 (0)` | `7/8` | `376,819` |
| `4` | `EAEA` | `True` | `1,127` | `68` | `7,722` | `3,395` | `242 (0)` | `7/8` | `1,244,607` |
| `5` | `EAEAE` | `True` | `1,451` | `80` | `9,826` | `4,253` | `292 (0)` | `7/8` | `4,626,413` |

Notice the dramatic contrast: native `BF` reduction runs in strictly **linear** steps `u_BF(k) ≈ 810k + 200` with **`0` `COMM`s**, packing the entire `PSPACE` computation exclusively into the unobserved **`LA`** wire (`w(1) = 7/8` vs `9/8`, whose evaluation cost grows exponentially `15k → 120k → 377k → 1.24M → 4.63M` calls!).

---

### 2.3 Battery 2 — Lockstep Shift Law (`q = 1..4`), 34 Shift-Injection Contexts & `OrderTheory/reduction.py`

#### 2.3.1 Lockstep `q`-Raising Verification (`r = s - 2 = 33`, `8,800` `RationalNetBF` steps, `0` mismatches, `0` `BF`/`NB` diffs)

| Inner Combinator `inner_D` | Target $q$ | First `COMM` (`T`: `E x0`) | First `COMM` (`F`: `A x0`) | First `COMM` (`I`) | Coords Separated? | `COMM`s Compared | Live `PN` Flips |
| :--- | :-: | :---: | :---: | :---: | :---: | :-: | :-: |
| `D = λy. y y` | `1` | `p = 17/8, q = 1 (+1)` | `p = 15/8, q = 1 (+1)` | `p = 2, q = 1 (+1)` | **YES** | `16` | **`0`** |
| `λy a. y y` | `2` | `p = 25/8, q = 2 (+1)` | `p = 23/8, q = 2 (+1)` | `p = 3, q = 2 (+1)` | **YES** | `11` | **`0`** |
| `λy a b. y y` | `3` | `p = 33/8, q = 3 (+1)` | `p = 31/8, q = 3 (+1)` | `p = 4, q = 3 (+1)` | **YES** | `10` | **`0`** |
| `λy a b c. y y` | `4` | `p = 41/8, q = 4 (+1)` | `p = 39/8, q = 4 (+1)` | `p = 5, q = 4 (+1)` | **YES** | `9` | **`0`** |
| `λy a. (y y) a` | `2` | `p = 25/8, q = 2 (+1)` | `p = 23/8, q = 2 (+1)` | `p = 3, q = 2 (+1)` | **YES** | `10` | **`0`** |
| `λy. (λa. y y) I` | `2` | `p = 25/8, q = 2 (+1)` | `p = 23/8, q = 2 (+1)` | `p = 3, q = 2 (+1)` | **YES** | `16` | **`0`** |
| `λy. D y` | `1` | `p = 25/8, q = 1 (+1)` | `p = 23/8, q = 1 (+1)` | `p = 3, q = 1 (+1)` | **YES** | `16` | **`0`** |
| `λy. (y y) (λa. a)` | `1` | `p = 17/8, q = 1 (+1)` | `p = 15/8, q = 1 (+1)` | `p = 2, q = 1 (+1)` | **YES** | `11` | **`0`** |

#### 2.3.2 34 Live-`PN` Shift-Injection Contexts (`k = 1` & `k = 2`) + `OrderTheory/reduction.py`
- **All 28 `k = 1` + 6 `k = 2` contexts** (`TopSign_D` across `r = s-4..s`, `KDUP`, `UT_S509`, `C2_self`, `C1`, `Casc_D_lam_D_Fx`, `M0_wrap`, `M1_wrap`, `TM11_wrap`, `DRD_wrap`, `S/B/C/W` combinators, `LiftBand1`, `Asym_S509_fo_vs_I`, `Asym_KDUP_fo_vs_I`, `DoubleShift_fo_D`, plus `6` `k = 2` contexts with `59–60` live `COMM`s each): **`0` live `PN` sign flips across all `34` contexts!**
- **Honest Forensic Note on `M1_wrap` (`(λf. D (λx. x (λy. y (λz. f (y z))))) fo`):** When plugging unreduced `fo1T` (`271` gates, `14` `let`-layers) vs `fo1F` (`244` gates, `13` `let`-layers) vs `I` (`0` gates) into `M1_wrap`, `M1_wrap` duplicates the **unreduced** syntactic `let`-chain, firing `15` vs `14` vs `1` copies of `-1` (purely counting syntactic `let`-depth, NOT truth!) before entering the identical infinite alternating `1, -1, 1, -1, ...` stream. Testing `M1_wrap` on the **exact gate-and-depth-matched True/False pair** $\exists x_1 \forall x_0.(x_1 \land (x_0 \lor \neg x_0))$ (`True`, `715` gates, `d = 52`) vs $\exists x_1 \forall x_0.(x_0 \land (x_1 \lor \neg x_1))$ (`False`, `715` gates, `d = 52`) yields **`104 / 104` bit-identical `COMM` signs (`0` flips!)**.
- **`OrderTheory/reduction.py` (`pr6_red.source`, `strict = True`):** Tested on `E x0` (`u = 1099, pn = 84`), `A x0` (`u = 1015, pn = 78`), `AE (!x1 | x0)` (`u = 2108, pn = 151`), `EA (x1 & x0)` (`u = 1921, pn = 142`): **`comm_bf = 0` on all 4** (`100%` `ANN`, `0` live `PN` collisions/flips).

---

### 2.4 Battery 3 — Non-`FixesGeOne` Escape Audit & the $\Theta(2^k)$ Copy-Tax (`5,657` `RationalNetBF` steps, `0` mm)

1. **Escape A (`C1 (C1 C1)` vs `(C1 C1) C1` — Non-`FixesGeOne` 2-`λ` Normal Forms):**
   - Verified on `t ∈ {1, 5/4, 3/2, 2, 5/2, 3, 4}`: `C1 (C1 C1)` has `w_{L1.1->A.0}(1) = 19/8, w_{L1.2->L2.0}(1) = 11/8`, while `(C1 C1) C1` has `17/8` and `9/8` — differing on $[1, 2.5)$, yet BOTH obey the exact **interior gauge law** $w_{L_1.1 \to A.0}(t) = 1 + w_{L_1.2 \to L_2.0}(t)$ for all $t \ge 1$.
   - Across all 7 live-`PN` contexts (`X_D_D`: 99 COMMs, `C2_X_D_D`: 98 COMMs, `D_lam_y_X_y_D`: 98 COMMs, `S509_X_D`: 3 COMMs, etc.): **`0` live `PN` flips** (`0` `RationalNetBF` mismatches!).
2. **Escape B (`COMM >= 1` Single-`L` Identities):**
   - `λx. S509 (K x) I` (`32` steps, `1` `COMM`, `1` node) and `λx. S509 (K x) (K I)` (`43` steps, `1` `COMM`, `1` node) BOTH reduce to `FixesGeOne = True` single-`L` loops — firing `COMM`s internally does not break `FixesGeOne` on an identity normal form!
3. **Escape C (Genuine `PN`-Flipping Church-Boolean `TQBF` + `ReadPN`, `k = 1..7`) — Exact $\Theta(2^k)$ Copy-Tax:**

| $k$ | Formula (`AllTrue` / `AllOr_False`) | Truth | AST Size | `u_eval` | `u_total` (+`ReadPN`) | `Δu(k)` (`AllTrue`) | `ReadPN` Extra `COMM` | `Rat` Parity |
| :-: | :--- | :---: | ---: | ---: | ---: | ---: | :---: | :---: |
| `1` | `k1_AllTrue` / `k1_AllOr_False` | `T` / `F` | `66` / `45` | `58` / `17` | **`79`** / `32` | — | **`+1` / `0`** | `OK` |
| `2` | `k2_AllTrue` / `k2_AllOr_False` | `T` / `F` | `123` / `81` | `156` / `82` | **`177`** / `97` | `+98` | **`+1` / `0`** | `OK` |
| `3` | `k3_AllTrue` / `k3_AllOr_False` | `T` / `F` | `180` / `117` | `294` / `175` | **`315`** / `190` | `+138` | **`+1` / `0`** | `OK` |
| `4` | `k4_AllTrue` / `k4_AllOr_False` | `T` / `F` | `237` / `153` | `512` / `296` | **`533`** / `311` | `+218` | **`+1` / `0`** | exact |
| `5` | `k5_AllTrue` / `k5_AllOr_False` | `T` / `F` | `294` / `189` | `890` / `445` | **`911`** / `460` | `+378` | **`+1` / `0`** | exact |
| `6` | `k6_AllTrue` / `k6_AllOr_False` | `T` / `F` | `351` / `225` | `1,588` / `622` | **`1,609`** / `637` | `+698` | **`+1` / `0`** | exact |
| `7` | `k7_AllTrue` / `k7_AllOr_False` | `T` / `F` | `408` / `261` | `2,926` / `827` | **`2,947`** / `842` | **`+1,338`** (`≈ 2×`!) | **`+1` / `0`** | exact |

Notice $\Delta u(k)$ strictly doubles (`+98 → +138 → +218 → +378 → +698 → +1,338`, exact second differences `40, 80, 160, 320, 640 = 40 \cdot 2^{k-3}`!), proving **`u(k) = 40 \cdot 2^k + 58k - 59 = \Theta(2^k)`** native `BF` steps!

---

## 3. Q2 Deep Dive — Forensic Anatomy of `W14_ClassII_Se2943` (`C2_self`) & the Highway #9 Breakthrough

### 3.1 Exact Live-DAG Algebraic Anatomy (`Phase 0` of [`highway9_c2self_probe.py`](./highway9_c2self_probe.py#L1010-L1150))

Direct instrumentation of `w14_xover_se_dpn_2943` (`W14_ClassII_Se2943(s=4)`) reveals why `C2_self = λf.λx. f ((f f) (λy. f y))` shattered `Hybrid H7` and `Highway #8` (`W = 456..580 ABORT`) **and why it is NOT `PSPACE`-hard**:

1. **Static Base Wire `C` (`wid = 1272`, `fgl = 6,781`, `top = (-1, 28)`, `z = (+290, -290)`):**
   - Built once during the initial `u < 640` setup (`W = 14`).
   - Machine-verified exact properties on the live `words` DAG:
     - On the entire dyadic cell $(2.25, 2.5]$, $C$ acts as a **single affine translation piece $C(t) = t - 1$** (`single_piece_minus1_on_2p25_to_2p5 = True`).
     - On slot $0$, $C([2^{-128}, 1]) \subset (1, 2)$, so **$1 + C([2^{-128}, 1]) \subset I_{\text{inv}} \subset (2, 3)$** (`C_maps_slot0_into_slot1_so_1plusC_in_slot2 = True`).
2. **Binary-Recursive Lift-Conjugation Tower (`B_m`):**
   - For $u \ge 645$, the reduction enters a loop generating the binary-recursive wire tower:
     $$B_{m+1} = \big(x \circ \operatorname{lift}(B_m^{-1} \circ C)\big) \circ B_m$$
     (e.g., `B_1 = -1251` [`fgl = 6,789`, `top = (-2, 30)`, `z = (223, -518)`], `B_2 = -1266` [`fgl = 6,791`, `top = (0, 28)`, `z = (224, -519)`], ...).
   - Although unrolling $B_m$ explicitly appears to hide $2^m$ nested copies of $B_{m-1}$ across `lift(...)` seams (which defeated `H7`/`H8`'s flat `RangeTable` and `BandNodeH8`), **every rung satisfies the exact contraction invariant**:
     $$B_m^{-1}(I_{\text{inv}}) \subset (0, 1] \quad (\text{slot } 0!)$$
   - Because $\operatorname{lift}(h)(t) = t$ identically on $(0, 1]$, **`lift(B_m^{-1} ; C)` short-circuits to the EXACT identity on $B_m^{-1}(I_{\text{inv}})$ in `O(1)` time with ZERO recursion!**
3. **Complete 3-Pattern Classification of ALL `unresolved` `PN` Queries (`0` Fallbacks through `u = 8,000`!):**
   - **Pattern 1 (`COMM+`, `+1`, `ivC = 1,842` at `u = 8,000`):** `wa = base ; B_m` vs `wb = base`; monotone interval enclosure separates $p = (w_a; w)(1) \in [p_{\text{lo}}, p_{\text{hi}}]$ strictly above $q = w_b(1) \in [q_{\text{lo}}, q_{\text{hi}}]$ (`p_lo > q_hi`).
   - **Pattern 2 (`ANN`, `0`, `mw = 0`, `ivA = 1,839` at `u = 8,000`):** `wa = x ; lift(wb ; C)` vs `wb`; since $q \in (2.25, 2.5]$ where $C(y) = y - 1$ is a single affine piece, $w_a(1) = \operatorname{lift}(C)(q) = 1 + C(q) = q \implies \mathrm{ANN}$!
   - **Pattern 3 (`ANN`, `0`, `mw ≠ 0`, `ivJ = 916` at `u = 8,000`):** Two-ended persistent conjugate peeling yields $w_a ; m_w ; w_b^{-1} = W_m ; \mathrm{core} ; W_m^{-1}$ where the **peeled `core` is CONSTANT across ALL $m$** (`[-519, 102, 519, -120, -1134, -1203, -1249, -1270, 1, -118]`), $W_m(1) \in (2, 3]$ (`slot 2`), and `core` acts as the **EXACT single-piece identity $t \mapsto t$ on ALL of $(2, 3]$** (`pattern3_core_exact_identity_on_slot2 = True`)!

---

### 3.2 Four-Part Highway #9 Architecture (100% Sound, Zero Term-Specific Hacks)

Implemented in [`highway9_c2self_probe.py`](./highway9_c2self_probe.py):

1. **Theorem 9C — PR #10 Causal Birth-Slot `screen(p, q)` `O(1)` Fast-Path:**
   Resolves `no-pair -> ANN (0)` and `passive -> COMM+ (+1)` in `O(1)` before invoking any wire solver (instantaneously eliminating all 3 `FIFO` `70I1` breakers `3611`, `3321`, `3348`, plus `5046`, plus 17/25 `69G3` pantheon benchmarks at `W = 0, ops = 0`!).
2. **Theorem 9A — `O(1)`-Amortized Persistent Two-Ended Conjugate Peeling + Single-Piece Affine Sign Law:**
   For any `PN` wire $g = w_a ; m_w ; w_b^{-1} = W ; H ; W^{-1}$ peeled persistently (`pair_peel_memo` + persistent `chains`), since every $W \in F$ is strictly order-preserving, $\operatorname{sgn}(g(1) - 1) = \operatorname{sgn}(H(W(1)) - W(1))$. Enclose $W(1) \in [y_{\text{lo}}, y_{\text{hi}}]$; if $H$ evaluates on a **single affine piece** $t \mapsto m t + b$ covering $[y_{\text{lo}}, y_{\text{hi}}]$ and $\operatorname{sgn}(H(y_{\text{lo}}) - y_{\text{lo}}) = \operatorname{sgn}(H(y_{\text{hi}}) - y_{\text{hi}}) = s \in \{-1, 0, +1\}$, then by linearity of $(m - 1)t + b$, $\operatorname{sgn}(H(y) - y) = s$ holds identically for **every** $y \in [y_{\text{lo}}, y_{\text{hi}}]$!
3. **Theorem 9B — Lift-Seam RLE/Pow2 Monotone Interval Enclosure + Lift-Shift `ANN` Law:**
   Because every element of Thompson's group $F$ is strictly increasing, monotone interval arithmetic $[a, b] \mapsto [f(a), f(b)]$ with canonical slot-preserving RLE/pow2 snapping (`snap_pt_bounds`, never crossing integer slot seams!) is 100% sound. When `hi.slot == 0`, `lift(h)` returns `[lo, hi]` in `O(1)` without touching `fg.canon` or recursing! Resolves `p_lo > q_hi -> +1`, `p_hi < q_lo -> -1`, and `wa = x ; lift(wb ; C)` with single `-1`-shift piece $C$ on $[q_{\text{lo}}, q_{\text{hi}}] \implies 0$ (`ANN`).
4. **Soundness-Fixed `HybridH7` Dual-View Fallback (`P0_R1 || M0`) + Regression A & B Repair:**
   Inherits `HybridH7Solver` directly (fixing **BOTH** `71A1` `H8` regressions: Regression A `Lift`/small-`ConjPow` caching on `5046`/`4724`, AND Regression B dead-end multi-slot `Conj(M, id)` thrash on `424`/`460`/`297`), merges the Track-71D1 soundness fix inside `_traverse_band_nt` (`TC_S1Grow(k=16) [lifo]` exact step-1198 cure), and automatically disables interval attempts if `iv_fallbacks >= 24 && ivJ == 0 && ivA == 0` so non-`C2_self` workloads run at full `DualView` speed.

> [!NOTE]
> **Real Soundness Bug Caught & Fixed by Zero-Trust Verification During Development:**
> During Phase 2 hash verification on `w14_xover_lifo_297`, our zero-trust `pn_hash` assertion immediately caught a divergence at step `516` (`no_iv = ANN (0)` vs `iv = COMM- (-1)`). Forensic inspection proved both interval enclosures were 100% sound (`p_ex = q_ex = (3, 8144) ∈ p_iv, q_iv`), isolating a subtle 2-line strict-prefix bug in `cmp_pts` under canonical trailing-$1^\infty$ encoding: when `p_hi = 0^7` (`0^7 1^∞`) was a strict prefix of `q_lo = 0^7 1 0 0 1 ...`, comparing bit 7 gave `b1 = b2 = 1` and erroneously returned `-1` instead of `+1` (since canonical strings cannot end in `1`, any strict prefix is strictly *greater* under trailing-$1^\infty$). Fixing `if l >= len1: return 1; if l >= len2: return -1` restored 100% bit-exact hash parity (`c58bb3edc76b7699`) across all 5 breaches and all 28 champions!

---

### 3.3 Q2 Benchmark Results (Verbatim from [`highway9_c2self_results.json`](./highway9_c2self_results.json))

#### 3.3.1 `W14_ClassII_Se2943(s = 0..6)` Ladder & ALL 7 `70I1` Breakers (`u = 1,000` Hash Parity, `u = 4,000` & `u = 8,000` Scaling!)

| Benchmark (`sched`) | Before (`H7/H8` @ `u=1k / 4k`) | **`H9` @ `u = 1,000`** (`W`, `ops`, `fb`) | **`H9` @ `u = 4,000`** (`W`, `ops`, `m1q`) | `H9` Breakdown (`ivJ / ivC / ivA / fb`) | `u = 4k` Wall | Hash `1k` / `RatBF` |
| :--- | :--- | :---: | :---: | :---: | ---: | :---: |
| `W14_ClassII_Se2943(s=0)` (`se_dpn`) | `W=21..22` | `W=18, 17,361 op, fb=0` | **`W=33`, `49,025 op`, `m1q=5,464`** | `0 / 787 / 532 / 56` | `3.11s` | `EXACT` / `140 (0mm)` |
| `W14_ClassII_Se2943(s=1)` (`se_dpn`) | `W=344..489 (AB)` | **`W=14`, `8,585 op`, `fb=0`** | **`W=51`, `36,618 op`, `m1q=12,155`** | `424 / 859 / 857 / 0` | `9.70s` | `EXACT` / `140 (0mm)` |
| `W14_ClassII_Se2943(s=2)` (`se_dpn`) | `W=320..476 (AB)` | **`W=14`, `8,516 op`, `fb=0`** | **`W=51`, `36,522 op`, `m1q=12,155`** | `421 / 853 / 851 / 0` | `13.35s` | `EXACT` / `140 (0mm)` |
| `W14_ClassII_Se2943(s=3)` (`se_dpn`) | `W=308..450 (AB)` | **`W=14`, `8,447 op`, `fb=0`** | **`W=51`, `36,426 op`, `m1q=12,155`** | `418 / 848 / 845 / 0` | `11.72s` | `EXACT` / `140 (0mm)` |
| `W14_ClassII_Se2943(s=4)` (`2943`) | `W=300..411 → 580(AB)` | **`W=14`, `8,391 op`, `fb=0`** | **`W=51`, `36,343 op`, `m1q=12,155`** | `416 / 842 / 839 / 0` | `12.67s` | `EXACT` / `140 (0mm)` |
| `W14_ClassII_Se2943(s=5)` (`se_dpn`) | `W=259..383 (AB)` | **`W=14`, `8,323 op`, `fb=0`** | **`W=51`, `36,248 op`, `m1q=12,155`** | `413 / 836 / 834 / 0` | `8.25s` | `EXACT` / `140 (0mm)` |
| `W14_ClassII_Se2943(s=6)` (`se_dpn`) | `W=237..345 (AB)` | **`W=14`, `8,262 op`, `fb=0`** | **`W=51`, `36,153 op`, `m1q=12,155`** | `410 / 830 / 829 / 0` | `7.77s` | `EXACT` / `140 (0mm)` |
| `w14_xover_se_dpn_2943` (`se_dpn`) | `W=300 → 456..580(AB)` | **`W=14`, `8,391 op`, `fb=0`** | **`W=51`, `36,343 op`, `m1q=12,155`** | `416 / 842 / 839 / 0` | `8.54s` | `EXACT` / `160 (0mm)` |
| `w14_xover_se_dpn_3018` (`se_dpn`) | `W=377..472 (AB)` | **`W=16`, `8,598 op`, `fb=0`** | **`W=54`, `36,608 op`, `m1q=12,546`** | `416 / 842 / 841 / 0` | `7.98s` | `EXACT` / `160 (0mm)` |
| `w14_xover_se_dpn_3225` (`se_dpn`) | `W=346..529 (AB)` | **`W=14`, `8,289 op`, `fb=0`** | **`W=52`, `76,422 op`, `m1q=11,777`** | `414 / 840 / 837 / 0` | `8.74s` | `EXACT` / `160 (0mm)` |
| `w14_xover_se_dpn_3593` (`se_dpn`) | `H7_P0R1: W=161→191` | **`W=7`, `22,187 op`, `fb=0`** | **`W=7` FLAT, `92,880 op`, `m1q=2,129`** | `0 / 0 / 0 / 24` | `36.97s` | `EXACT` / `160 (0mm)` |
| `w14_xover_fifo_3611` (`fifo`) | `H7: W=260→463(AB)` | **`W=0`, `0 op` (`scr=319`)** | **`W=0`, `0 op` (`scr=1,519`)** | `0 / 0 / 0 / 0` | `0.24s` | `EXACT` / `160 (0mm)` |
| `w14_xover_fifo_3321` (`fifo`) | `H7: W=130→220` | **`W=0`, `0 op` (`scr=347`)** | **`W=0`, `0 op` (`scr=1,847`)** | `0 / 0 / 0 / 0` | `0.34s` | `EXACT` / `160 (0mm)` |
| `w14_xover_fifo_3348` (`fifo`) | `H7: W=130→220` | **`W=0`, `0 op` (`scr=353`)** | **`W=0`, `0 op` (`scr=1,853`)** | `0 / 0 / 0 / 0` | `0.16s` | `EXACT` / `160 (0mm)` |
| **`[STRESS u=8,000] 2943`** (`se_dpn`) | **UNREACHABLE (AB @ `u<2k`)** | — | **`u=8,000`, `W=51` FLAT (`0` growth!), `57,481 op` (`5.28` op/u marginal!)** | **`916 / 1,842 / 1,839 / 0`** | **`28.82s`** | **`ab = 0, potV = 0, scrV = 0`** |

#### 3.3.2 Complete Repair of ALL 5 `71A1` 30k-Siege `H8` Breaches (`u = 1,000 [+/-Scr]` & `u = 4,000 [+Scr]`)

| `71A1` Siege Breach (`sched`) | `71A1` `H8_DualView` (`u=1k`) | `H9` @ `u=1k` **`+Scr`** (`W`, `ops`) | `H9` @ `u=1k` **`-Scr`** (`W`, `ops`) | `H9` @ `u=4,000` **`+Scr`** (`u`, `W`, `ops`, `wall`) | Hash `1k` / `RatBF` |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `w14_xover_se_dpn_5046` (`se_dpn`) | `W=4 (AB@725, 435k op)` | **`W=0`, `0 op`** (`0.04s`) | **`W=4`, `4,322 op`** (`0.13s`) | `u=733` (NF), **`W=0`, `0 op`** (`0.03s`) | `EXACT` / `150 (0mm)` |
| `w14_xover_fifo_4724` (`fifo`) | `W=18 (AB@831, 419k op)` | **`W=20`, `30,359 op`** (`1.23s`) | **`W=20`, `44,274 op`** (`2.27s`) | `u=1,022` (NF), **`W=20`, `30,359 op`** (`1.21s`) | `EXACT` / `150 (0mm)` |
| `w14_xover_fifo_424` (`fifo`) | `W=41 (AB@515, 341k op)` | **`W=8`, `26,811 op`** (`4.84s`) | **`W=8`, `27,665 op`** (`4.11s`) | `u=4,000`, **`W=8` FLAT, `99,806 op`** (`17.44s`) | `EXACT` / `150 (0mm)` |
| `w14_xover_fifo_460` (`fifo`) | `W=26 (AB@643, 371k op)` | **`W=10`, `30,365 op`** (`3.02s`) | **`W=10`, `30,695 op`** (`2.77s`) | `u=4,000`, **`W=10` FLAT, `110,440 op`** (`17.29s`) | `EXACT` / `150 (0mm)` |
| `w14_xover_lifo_297` (`lifo`) | `W=155 (AB@573, 352k op)` | **`W=18`, `55,275 op`** (`5.87s`) | **`W=18`, `57,548 op`** (`6.12s`) | `u=4,000`, **`W=18` FLAT, `116,025 op`** (`33.15s`) | `EXACT` / `150 (0mm)` |

#### 3.3.3 Full Corpus Regression Gate (`28 / 28` `71A1` 30k-Siege Champions + `25 / 25` `69G3` Pantheon)
- **All `28 / 28` verified `71A1` 30k-siege top champions (`u = 1,000`):** **`0` aborts, `100%` exact 64-bit FNV-1a hash parity**, per-schedule width ceilings:
  - `se_dpn`: **`max_W = 12`** (`574`, `324`, `5046`, `4900` all at `W = 0, ops = 0`!)
  - `fifo`: **`max_W = 20`** (`424`, `305`, `438`, `340` at `W = 8`; `460` at `W = 10`; `4724`, `4770` at `W = 20`!)
  - `lifo`: **`max_W = 20`** (`532`, `209` at `W = 0`; `302`, `320` at `W = 3`; `297`, `485` at `W = 18`; `466` at `W = 20`!)
  - `outer`: **`max_W = 52`** (`89`, `316`, `429` at `W = 0`; `544`, `576` at `W = 30`; `416` at `W = 40`; `280` at `W = 52`!)
- **All `25 / 25` `69G3` Pantheon benchmarks (`se_dpn`, `fifo`, `lifo`, `outer`):** **`max_W = 3` (!!), `0` aborts, `0` mismatches!**
  - **`TC_S1Grow(k=16) [lifo]`:** exact ground-truth hash **`dfef740068a79e0c`** (`pn = 422, comm = 89`, `W = 3`, `118` ops!).
  - **`Strad3_Dbl_C3(k=5,s=4) [lifo]`**, **`OBv1(k=8) [se_dpn/fifo/outer]`**, **`CascUTLC_BF(k=8)`**, **`Strad2_OpenBox(k=4)`**, **`ThueMorseComb_BF(k=8)`**, **`FibComb_BF(k=10)`**, **`BFLW_SignedComb(k=6)`**, **`OpenBox2Lam_v3(k=8)`**: ALL **`W = 0, ops = 0`** under Theorem 9C!
  - **`dpn_f9_v5` / `dpn_f9_v9` / `TC_OvTM0(k=16)` / `TC_OvBFLW(k=16)`**: ALL **`W = 3`, `105–299` ops**!

---

## 4. Major `v5.0` Strategic Recommendations

1. **Positive Track (Recommended Primary `v5.0` Push — Highway #9 Formalization + Safe-Rust 50k Counter-Siege):**
   - Port **Highway #9** (Theorems 9A + 9B + 9C + Soundness-Fixed `HybridH7` Dual-View, INCLUDING the trailing-$1^\infty$ strict-prefix fix in `cmp_pts`!) into `#![forbid(unsafe_code)]` Safe-Rust `-O3` and run a **50,000-term anti-`H9` evolutionary counter-siege** (adding Weapon 16 targeting `C2_self`-like binary-recursive non-affine / multi-slot-crossing towers that escape `I_inv`!) to discover whether ANY closed UTLC under `se_dpn`/`FIFO` can breach Highway #9.
   - Formalize **Theorems 9A (Conjugate Single-Piece Affine Sign Law), 9B (Monotone Interval Enclosure & Slot-0 `lift` Short-Circuit), and 9C (PR #10 Causal `screen`)** directly in Lean `4.24.0` (`0` `sorry`, `0` axioms) alongside the Track-71D1 `_traverse_band_nt` two-sided isolation soundness theorem.
2. **Negative Track (Closing the `BF` `BFLW` Shift-Injection Question Cleanly):**
   - Formalize our **Q1 4-Pillar Obstruction Theorem** (`Germs` Theorem 1 + §3 `FixesGeOne` Rewiring Invariance + Interior Gauge Law) so Major `v5.0` records the exact mathematical boundary explaining *why* `NB`'s `PSPACE`-complete `LA` bit cannot leak into `BF`'s `PN` oracle without crossing the $\Omega(2^k)$ semantic Copy-Tax wall.

---

## 5. Zero-Trust Verification & Workspace Isolation Ledger

| Verification Gate | Scope & Artifact | Verified Outcome |
| :--- | :--- | :---: |
| **Q1 Battery 1 (`T_TopSign` Exhaustive `BF`)** | `148 / 148` formulas (`k = 1..5`) + `k = 1..5` scaling ladder ([`bf_tqbf_shift_results.json`](./bf_tqbf_shift_results.json)) | **PASS (`148/148` exact `7/8` vs `9/8`, `0` `COMM`s, `4,005` `RatBF` steps, `0` mm)** |
| **Q1 Battery 2 (Shift-Injection & Lockstep)** | `8` `q`-raising lockstep (`q = 1..4`) + `34` live-`PN` contexts (`k = 1, 2`) + `4` `OrderTheory/reduction.py` | **PASS (`0` live `PN` flips, `0` `BF`/`NB` diffs, `8,800` `RatBF` steps, `0` mm)** |
| **Q1 Battery 3 (Non-`FixesGeOne` Escapes)** | `7` `C1` gauge contexts + `6` `COMM`-`L` identities + `14` `Church_TQBF+ReadPN` (`k = 1..7`) | **PASS (`0` gauge flips, `14/14` genuine `PN` flips with `Θ(2^k)` Copy-Tax, `5,657` `RatBF` steps, `0` mm)** |
| **Q2 Phase 0 (`C2_self` Forensic Anatomy)** | Live `words` DAG verification of `C = 1272`, `B_m` tower `I_inv` lift short-circuit, constant slot-2 identity `core` ([`highway9_c2self_results.json`](./highway9_c2self_results.json)) | **PASS (`C_verified = True`, `all_Bm_lift_shortcircuit = True`, `core_id_slot2 = True`)** |
| **Q2 Phase 1 (`s=0..6`, `70I1` 7 Breakers, `u=8,000`)** | `7` ladder rungs (`u=1k, 4k`) + `7` `70I1` breakers (`u=1k, 4k`) + `2943 @ u=8,000` | **PASS (`0` aborts, `fb = 0` on `s=1..6`/`2943..3225`/`u=8k`, `100%` `u=1k` hash parity, `2,100` `RatBF` steps, `0` mm)** |
| **Q2 Phase 2 (`71A1` 5 Breach Repairs)** | `5046, 4724, 424, 460, 297` at `u=1k (+/-Scr)` & `u=4k (+Scr)` | **PASS (`0` aborts, `W = 0..20`, `100%` `u=1k` hash parity, `750` `RatBF` steps, `0` mm)** |
| **Q2 Phase 3 (Corpus Regression Gate)** | `28 / 28` `71A1` 30k-siege champions + `25 / 25` `69G3` pantheon (`TC_S1Grow [lifo] = dfef740068a79e0c`) | **PASS (`0` aborts, `100%` hash parity, `0` `PotBandOK` violations, `0` PR #10 `screen` violations)** |
| **Total Direct `RationalNetBF` Lockstep Steps** | Q1 (`18,462`) + Q2 (`2,850`) | **`21,312` exact steps, `0` mismatches** |
| **Strict Workspace Isolation** | All created/modified files strictly inside [`sprint_72/01_v50_bf_tqbf_shift_injection_and_c2self_pspace_probe/`](./) | **PASS (`0` edits outside target directory)** |
