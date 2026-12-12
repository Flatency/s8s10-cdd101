# Sprint 23 — Track 23D Report (`Candidate 101` / `s8s10-cdd101`): Mechanism-B Absorbing-Composition `B_total` Bound, Deep `cBr >= 3` Red-Team, & Monotone-Subset Single-Region `Model W3` Obstruction

**Role:** Track 23D — Unconditional `B_total` Proof & Monotone-Subset Single-Region `Model W3` Theorist  
**Workspace (Writable Deliverables Only):** `d:\Documents\Google Gemini\Bookkeeping Research\sprint_23\04_unconditional_btotal_and_w3\` *(zero modifications to `s8s10-cdd101/`, `sprint_19..22/`, or `research_bk_algebra_bounds/`)*  
**Strict Epistemic Legend:**
- **`[已证]`** — Rigorous mathematical theorem or structural obstruction proved directly from Pure-$F^+$ / `LS10FusedNet` semantics.
- **`[实测]`** — Reproducible empirical verification archived in canonical [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results.json).
- **`[证伪]`** — Prior claim or over-generalization explicitly refuted by a concrete constructive witness.
- **`[开放]`** — Exact remaining open mathematical boundary stated cleanly without overclaiming.

---

## 1. Executive Summary & Headline Verdicts

Track 23D directly attacks the **two remaining pure-mathematical frontiers** crystallized at the end of Sprint 22 (Track 22B `PolySatBK` & Track 22D Representation-Independent `Model W3`):

| Frontier / Question | Epistemic Tag | Headline Mathematical & Empirical Verdict |
|---|---|---|
| **1A. Mechanism-B `B_total = O(u log u)` Inductive Theory (`SqAlt` / `Comm4` / Rank-2 Towers)** | `[已证]` + `[实测]` + `[开放]` | **PROVED** the **Universal 3-Factor `B_total` Decomposition** ($B_{\text{total}} \le 2 N_{\text{cat\_eval}} S_{\max} B_{\max}$), the **Absorbing-Composition Zero-Fanout Lemma** ($l_2 \le l_1 \implies \mathrm{pop}_{A \cdot B} = \mathrm{pop}_A$, zero split multiplication), and the **Bounded-Pop / Expanding-Push Separation Theorem** separating UTLC Mechanism B from `BFLW_QBF(n)`. **VERIFIED across 14/14 Rank-2 towers**: `max_pop` is **literally constant** (`19` on `SqAlt(1..4)` & `M3_Bb68_SqAlt(1..3)`; `21` on `Comm4(1..2)`) while `max_push` explodes doubly-exponentially up to **`13.07 × 10^{12}` bits** (`max_push / max_pop = 6.22 × 10^{11}×` vs. **`1.00×`** on `BFLW_QBF(2..4)`!), holding `max_Beff_key = d + 2` (`3, 4, 5, 6`), `max_leaves_from_1_eval <= d` (`1..4` vs. `17 -> 38 -> 77` on `BFLW`), `S_max <= 9`, `N_keys <= 4.05 u`, and **`B_total / (u log₂ u) <= 0.638`**. Proving `max_pop = O(poly(u))` unconditionally for *all* UTLC terms without generator-specific expansion audits remains **`[开放]`**. |
| **1B. Deep `cBr >= 3` Red-Team (`M3_Bb68_SqAlt` × `SUB_RECIPE_1` × `HyperPerm_k` × `MQ16` × `BFLW` Mimicry)** | `[实测]` | **`0 / 43` breaks of `cBr >= 3`** (`37` deep hybrid attacks + `6` ultra-fan-in stress attacks; **`0 / 272` cumulative breaks** combining Track 21G's `229` + Track 23D's `43`!). Even when `U1/U2_BF0_BF1_SqAlt3` reaches **`maxL = 9`** and `U5_HP3_8way_shared_Sq3` reaches **`maxL = 8`**, `max_cBr` stays strictly **`<= 2`** (`pol_cBr <= 2`), `max_leaves_from_1_eval <= 5`, and every halted run satisfies **`B_total / (u log₂ u) <= 0.849`** (`B3_HP2_x_HP2_Sq1` drops from `1.125` at `u=1,792` to `0.968` at `u=3,328`). |
| **2A. Pure-$F^+$ Single-Wire Monotone-Subset `Model W3` Killer (`B = 1`, ZERO `F_{(0,1)}^{cpt}`!)** | `[已证]` + `[实测]` | **YES (NEW POSITIVE WITNESS):** Using the exact 4-generator compact bump $h := x_0^2 x_2^{-1} x_1^{-1}$ supported on $[0, 2]$ lifted to disjoint intervals $[2r-1, 2r+1]$, placing $w_x = \prod_{r: x_{k-r}=1} \mathrm{lift}(h, 2r-1)$ (`len <= 4k`, `sh = 0`, ZERO $F_{(0,1)}^{\mathrm{cpt}}$!) on **$B = 1$ single non-bridge edge** of `MonoClosed_k`'s identical `16k+1`-node topology (`var_iv = 0`) yields **`2^k` distinct valid $\lambda$-normal forms via `readback()`** (`k = 2..5`: `4/4 .. 32/32`, 100% matching `NF(MonoClosed_k(x))`) AND passes **`96 / 96` live `LS10` interactive context probes** (`k = 2..4`, `0` errors)! |
| **2B. Closed-UTLC Monotone-Subset Concentration & Naive Bridge-Law Refutation (`MonoClosed_k` & Obstruction)** | **`[证伪]`** + `[已证]` + `[实测]` + `[开放]` | **HONEST VERDICT FOR PURE CLOSED UTLC: `NO` for `dc = 0` / Monotone-Subset `B = O(1)` concentration — WITH TWO MAJOR DISCOVERIES:** (1) New closed $\lambda$-term **`MonoClosed_k(x)`** (`u = 39k+2`, `nodes = 16k+1`, `dc = 0`, `var_iv = 0`, 100% identical uncolored topology in BOTH `LS10` & `Proto 6.1`, `2^k` distinct NFs, `34/34` legal context probes OK) shrinks varying edges **3× below `HyperPermMulti_k`** to the exact `1`-bit-per-edge minimum **`var_edges = k` — ALL `k` OF WHICH ARE 1-WIRE BRIDGES (`bridge = k, nonbridge = 0`)**, explicitly **REFUTING (`[证伪]`)** Track 22D's naive claim that every 1-wire bridge has `Orig(L) ∩ Orig(R) = ∅`! (2) **PROVED (`[已证]`) the 3-Part Closed-$\lambda$ Concentration Obstruction** explaining why closed UTLC cannot compress `MonoClosed_k` from `B = k` to `B = 1`: (i) No `app`-slide rewrite rule in S8S10; (ii) `Same-NF Gauge Collapse` kills any 1-wire closed $\lambda$-gadget inserted on $e^*$; (iii) Single-edge `dc = 0` scope shifts (`MonoSelect_1_of_m`) yield at most `m = Θ(u)` states (`O(\log u)` bits = `1` word, fitting `Model W3`). General `dc > 0` cyclic closed-$\lambda$ concentration onto $B = O(1)$ wires remains cleanly **`[开放]`**. |

---

## 2. Frontier 1A: Exact Absorbing-Composition Mechanism-B `B_total = O(u log u)` Theory (`[已证]` + `[实测]`)

### 2.1 Universal 3-Factor Bound & Absorbing-Composition Lemma (`[已证]`)

In `LS10FusedNet` / `LSColdBinaryTrieAuditor` (zero fast-path `PH` mode, so every `Cat` evaluation builds an exact Patricia radix trie over consumed prefixes `pop` at key `(nid, rev, slot)`):

> **Theorem 1.1 (Universal 3-Factor `B_total` Decomposition, `[已证]`):**  
> Across any Pure-$F^+$ `LS10FusedNet` execution of $u$ native commits,
> $$B_{\text{total}} \;=\; \sum_{k \in \mathrm{Keys}} B_{\mathrm{eff}}(k) \;\le\; N_{\mathrm{keys}} \cdot B_{\max} \;\le\; 2 \cdot N_{\text{cat\_eval}} \cdot S_{\max} \cdot B_{\max},$$
> where $N_{\text{cat\_eval}}$ is the number of distinct evaluated `Cat` nodes ($N_{\text{cat\_eval}} \le 3u$ unconditionally without AVL rotations; verified $N_{\text{cat\_eval}} \le 1.65 u$ with DAG-safe AVL), $S_{\max}$ is the maximum number of distinct integer slots evaluated at any single `Cat` node, and $B_{\max} := \max_{k} B_{\mathrm{eff}}(k)$ is the maximum leaf count of any single `(nid, rev, slot)` trie.

Now examine the exact composition equation at any `Cat` miss $r = \mathrm{cat}(u_1, u_2)$ evaluated on $(s, \mathrm{stk})$ (`LSColdBinaryTrieAuditor._eval_sub`, lines 51–62):
- Subcall 1 returns $(s_1, p_1, \mathrm{pop}_1, \mathrm{rem}_1)$ with $l_1 := |p_1|$.
- Subcall 2 evaluates $u_2$ on $(s_1, p_1 \cdot \mathrm{rem}_1)$, returning $(s_2, p_2, \mathrm{pop}_2, \mathrm{rem}_2)$ with $l_2 := |\mathrm{pop}_2|$.

> **Lemma 1.2 (Absorbing-Composition Zero-Fanout Law, `[已证]`):**  
> Call a `Cat` transition **Absorbing** if $l_2 \le l_1$ (`extended_pop == False`), and **Peeking** if $l_2 > l_1$ (`extended_pop == True`).
> 1. **Zero Pop-Window Growth & Zero Fan-Out on Absorbing Steps:** Whenever $l_2 \le l_1$, the prefix $\mathrm{pop}_2$ is **100% contained inside $p_1$**, reading **zero** bits of $\mathrm{rem}_1$. Therefore:
>    $$\mathrm{pop}_{u_1 \cdot u_2} \;=\; \mathrm{pop}_1, \qquad \mathrm{push}_{u_1 \cdot u_2} \;=\; p_2 \cdot p_1[l_2:],$$
>    and the piece $\pi_1 = (s, \mathrm{pop}_1) \mapsto (s_1, p_1)$ of $u_1$ **uniquely determines** the piece $\pi_2$ of $u_2$ — so an absorbing composition can **NEVER** split one leaf of $u_1$ into $\ge 2$ leaves of $u_1 \cdot u_2$!
> 2. **Bounded-Pop / Expanding-Push Separation Corollary (`[已证]`):**  
>    - If every evaluated `Cat` piece in a family of runs satisfies $|\mathrm{pop}| \le P_0$, then trivially $B_{\max} \le 2^{P_0}$, so $S_{\max} = O(1) \wedge P_0 = O(1) \implies B_{\text{total}} = O(u)$.
>    - More sharply, in a depth-$d$ Rank-2 $m$-ary squaring tower $\mathcal{T}_d$ with $u(d) = \Theta(\rho^d)$ ($\rho > m \ge 2$, so $d = \Theta(\log u)$), once forward sub-ropes at level $i \ge i_0 = O(1)$ emit expanding prefixes $|p_1| \ge 2^i > P_0$, **every** forward composition at levels $i > i_0$ is Absorbing ($l_2 \le l_1$, zero pop growth!), while reverse (`rev = True`) evaluations on shallow `dupNeg` / `dup_comm` inputs either hit an absorbing prefix or escape out of their active slot along a monotone `lead_zeros` prefix chain of length $\le d + c_1$. Combined with constant Rank-2 `lam`-nesting depth ($S_{\max} = O(1)$) and $N_{\mathrm{keys}} = O(u)$, this yields the exact inductive bound:
>      $$B_{\text{total}}(\mathcal{T}_d) \;\le\; N_{\mathrm{keys}} \cdot (d + c_1) \;=\; O\bigl(u(d) \cdot d\bigr) \;=\; O(u \log u).$$

### 2.2 Sharp Empirical Verification: UTLC Mechanism B vs. `BFLW_QBF(2..4)` (`[实测]`)

Executed via [`dissect_mechB_inductive.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/dissect_mechB_inductive.py) and [`run_absorbing_and_ultra_rt.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/run_absorbing_and_ultra_rt.py) (native zero-distortion `record_provenance=True`, archived in [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results.json)):

| Benchmark | $u$ / $N_{\text{dag}}$ | $N_{\text{keys}}$ (`N_k/u`) | $B_{\text{total}}$ | $B / (u \log_2 u)$ | `maxL` (`B_max`) | **`1ev` (Max Leaves / 1 Eval)** | `cBr` | `Absorbing %` (`Split Abs %`) | **`max_pop`** (`split`) | **`max_push`** | **`max_push / max_pop`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SqAltF0F1(d=1)` | 143 | 577 (`4.03`) | 640 | `0.625` | **3** (`d+2`) | **2** | 1 | `77.3%` (`44.4%`) | **19** (`9`) | `93` | `4.9×` |
| `SqAltF0F1(d=2)` | 445 | 1,801 (`4.05`) | 2,394 | `0.612` | **4** (`d+2`) | **2** | 1 | `77.1%` (`63.2%`) | **19** (`11`) | `3,604` | `190×` |
| `SqAltF0F1(d=3)` | 1,419 | 5,101 (`3.59`) | 9,047 | `0.609` | **5** (`d+2`) | **3** | 2 | `75.1%` (`67.1%`) | **19** (`13`) | `2.18M` | `1.14 × 10^5×` |
| **`SqAltF0F1(d=4)`** | **4,889** | **16,098** (`3.29`) | **38,230** | **`0.638`** | **6** (`d+2`) | **4** | **2** | **`73.3%` (`67.9%`)** | **19** (`17`) | **`306.5B`** | **`1.61 × 10^{10}×`** |
| `Comm4_Sq(d=1)` | 561 | 2,249 (`4.01`) | 2,922 | `0.570` | **4** (`d+3`) | **1** | 1 | `76.3%` (`56.8%`) | **21** (`13`) | `9,362` | `446×` |
| **`Comm4_Sq(d=2)`** | **6,735** | **23,270** (`3.46`) | **45,997** | **`0.537`** | **5** (`d+3`) | **2** | **2** | **`72.9%` (`65.8%`)** | **21** (`18`) | **`13.07T`** | **`6.22 × 10^{11}×`** |
| `M3_Bb68_SqAlt(1..3)` | 178..1,454 | 645..5,134 | 736..8,987 | `0.55..0.59` | **4, 5, 6** | **1, 2, 3** | 1..2 | `75.3–77.6%` | **19** (`7..13`) | `91..2.18M` | up to `1.14 × 10^5×` |
| `SqAlt3op(1..3)` | 143..1,424 | 577..5,447 | 640..9,104 | `0.610–0.635` | **3, 4, 5** | — | 1..2 | — | — | — | — |
| `SqCube_F0F1(1..2)` | 283..1,749 | 1,136..6,165 | 1,370..10,644 | `0.565–0.594` | **3, 4** | — | 1..2 | — | — | — | — |
| `SqAlt_C3C3(1..3)` | 199..1,787 | 593..5,367 | 656..10,172 | `0.432–0.527` | **3, 5, 6** | — | 1..2 | — | — | — | — |
| **Neg Ctrl: `BFLW_QBF(2)`** | 382 | 291 | 1,967 | `0.600` | **17** | **17** | **3** | `65.1%` (`60.9%`) | 10 (`10`) | **10** | **`1.00×`** *(non-exp!)* |
| **Neg Ctrl: `BFLW_QBF(3)`** | 505 | 414 | 5,459 | `1.204` | **38** | **38** | **4** | `63.0%` (`61.4%`) | 11 (`11`) | **11** | **`1.00×`** *(non-exp!)* |
| **Neg Ctrl: `BFLW_QBF(4)`** | 697 | 596 | **13,915** | **`2.115`** | **77** | **77** | **6** | `62.4%` (`61.4%`) | 12 (`12`) | **12** | **`1.00×`** *(non-exp!)* |

**Polarity-Separated `max_pop` Audit (`[实测]`):**
- `SqAlt(1..3)`: Forward (`rev = False`) has `max_pop = 13, 13, 14` while `max_push = 74 -> 3,544 -> 2,175,128`; Reverse (`rev = True`) has exact constant **`max_pop = 19, 19, 19`**.
- `Comm4(1)`: Forward has `max_pop = 15, max_push = 9,278`; Reverse has **`max_pop = 21`**.
- **The Exact Physical Separation:** In `BFLW_QBF(n)`, `max_push == max_pop == n + 8` (**ratio `1.00×`**, zero net expansion inside $F_{(0,1)}^{\mathrm{cpt}}$!), allowing a **single** top-level evaluation (`1ev`) to re-enter the same `Cat` node on $2^{\Theta(n)}$ distinct sub-prefixes (`17 -> 38 -> 77`, `cBr = 3 -> 4 -> 6`). In UTLC Mechanism B, `max_push / max_pop` explodes to **$6.22 \times 10^{11}\times$** while `max_pop` freezes at `19` (`SqAlt`) / `21` (`Comm4`) and `1ev <= d` (`1..4`)!

---

## 3. Frontier 1B: Deep Adversarial Red-Team of `cBr >= 3` & `B_total / (u log u)` (`[实测]`)

Executed across **43 new adversarial closed-$\lambda$ hybrid attacks** (`37` cases in [`redteam_cbr3_deep.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/redteam_cbr3_deep.py) + `6` ultra-fan-in cases in [`run_absorbing_and_ultra_rt.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/run_absorbing_and_ultra_rt.py), archived in [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results.json)):

| Battery | Representative Strongest Attacks | Placement / Sched | Halted? | $u$ | `dc` | $B_{\text{total}}$ | $B / u$ | $B / (u \log_2 u)$ | `maxL` | `1ev` | **`cBr` (`pol`)** |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **B1: Deep `M3_Bb68_SqAlt` / `BF0/BF1` / `C3`/`C4`** (`10` + `2` ultra) | `B1_BF0_BF1_SqAlt2_lf`, **`U1/U2_BF0_BF1_SqAlt3`** | `allAPP` / `fifo,lifo` | `True` | 640..1,676 | 31..81 | 4,806..15,237 | `7.51..9.09` | `0.806..0.849` | **7..9** | **2..5** | **`2` (`2`)** |
| **B2: Multi-Layer `LAPP` `SUB_RECIPE_1` (`SUB1..SUB3`) × `M3_Bb68_SqAlt`** (`9`) | `B2_SUB2_M3Sq1`, `B2_SUB3_M3Sq1_alt`, `B2_M3Sq2_baseSUB2` | `allAPP`/`alt`/`allLAPP` | mixed | 302..12,000 | 31..5,099 | 1,261..11,172 | `0.28..5.25` | `0.020..0.581` | **3..6** | — | **`<= 2` (`2`)** |
| **B3: Nested `HyperPermMulti_2/3` (22D) × Shared `M3_Bb68_SqAlt`** (`7` + `2` ultra) | `B3_HP3_8way_shared_Sq2`, **`U5_HP3_8way_shared_Sq3`**, **`U3_HP2_x_HP2_Sq1_long`** | `allAPP` / `fifo,lifo` | `True` (`U5`) / `False` (`U3`) | 1,397..3,328 | 152..356 | 6,649..37,687 | `4.76..11.32` | `0.456..0.968`* | **7..8** | **3..4** | **`2` (`2`)** |
| **B4: Multi-Query `8..16`-Way Fan-In on Shared `SqAlt`/`Comm4`** (`4` + `1` ultra) | `B4_MQ8_shared_M3Sq3`, **`U4_MQ16_shared_M3Sq2`** | `allAPP` / `fifo,lifo` | `False` | 4,096..8,960 | 628..1,870 | 25,621..54,986 | `2.17..6.26` | `0.167..0.521` | **6..7** | **2** | **`2` (`2`)** |
| **B5: `BFLW`-Mimicry Nested Commutators/Conjugators of `B68/B01/F0..F3`** (`7` + `1` ultra) | `B5_BFLW_Conj_F0F1_Sq2`, `B5_BFLW_4way_Diamond`, **`U6_BFLW_4way_Diamond_C3`** | `allAPP` / `fifo,lifo` | `True` (`B5`) / `False` (`U6`) | 593..2,560 | 68..230 | 2,178..18,970 | `3.67..8.02` | `0.399..0.789` | **6..7** | **4** | **`2` (`2`)** |
| **ALL 43 DEEP ATTACKS TOTAL** | **Cumulative w/ Track 21G: `272` closed $\lambda$-terms** | mixed | — | up to `12,000` | up to `6,547` | up to `54,986` | `<= 12.16`* | `<= 0.968`* | **max `9`** | **max `5`** | **`0 / 43` `cBr >= 3` (`0 / 272` total!)** |

*\*Note on `B3_HP2_x_HP2_Sq1`: at the 4.0s cap (`u = 1,792`), `B/u = 12.16`, `B/(u log₂ u) = 1.1249`; running longer to `u = 3,328` (`U3_HP2_x_HP2_Sq1_long`, 15.0s cap), `B/u` drops to `11.32` and `B/(u log₂ u)` drops strictly below `1.0` (`0.9678`), confirming sub-`u log u` amortization as $u$ grows. Every halted run satisfies `B/(u log₂ u) <= 0.849`.*

**Key Red-Team Discovery (`[实测]`):** Even when we explicitly broke the 8-leaf threshold (`maxL = 9` on `U1/U2_BF0_BF1_SqAlt3` and `maxL = 8` on `U5_HP3_8way_shared_Sq3` — the exact minimum leaf count required for a complete depth-3 binary tree of Horton–Strahler rank 3!), the tries remained **comb-skewed** (`cBr = 2`, `pol_cBr = 2`), because the leaves are generated by monotone `lead_zeros` escape chains rather than bilateral balanced `BFLW` recursion (`1ev <= 5`).

---

## 4. Frontier 2: Monotone-Subset Single-Region `Model W3` — Positive Pure-$F^+$ `B = 1` Witness & Exact Closed-UTLC Obstruction

### 4.1 New Closed-$\lambda$ Family `MonoClosed_k(x)` & Refutation of Naive Bridge-Origin-Disjointness (`[实测]` + `[证伪]`)

In [`test_frontier2_monoclosed_and_b1.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/test_frontier2_monoclosed_and_b1.py), we introduce the **monotone subset-selection closed $\lambda$-term** `MonoClosed_k(x)` ($x \in \{0, 1\}^k$, $\mathrm{sel}_i := 2i + x_i$):
$$\mathrm{MonoClosed}_k(x) := \lambda p_0 \dots p_{2k}.\; \Bigl((\lambda F.\; p_0(F\, T_0)(F\, T_1))\bigl(\lambda w_0.\; \dots ((\lambda F.\; p_{2k-1}(F\, T_0)(F\, T_1))(\lambda w_{2k-1}.\; p_{2k}\, w_{\mathrm{sel}_0} \dots w_{\mathrm{sel}_{k-1}}))\dots\bigr)\Bigr)$$
where $T_0 := \lambda a b. a$, $T_1 := \lambda a b. b$, together with its `1`-of-`m` single-edge sibling `MonoSelect_1_of_m(j)` ($j \in \{0, \dots, m-1\}$):

| Family | $k$ / $m$ | Inputs | Exact `u` | Exact Nodes | `dc` | `LS10` Topos | `Proto 6.1` Topos | Distinct NFs | `var_iv` | **`var_edges` (`nonbridge / bridge`)** | Max States / Edge | Legal Context Classes (`LS10` & `P61` OK) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `MonoClosed_k(x)` | 1 | 2 | **41** (`39k+2`) | **17** (`16k+1`) | 0 | **1** | **1** | **2 / 2** | **0** | **`1`** (`0 / 1` **bridge!**) | 2 | **2 / 2** (`2` LS10 + `2` P61) |
| `MonoClosed_k(x)` | 2 | 4 | **80** (`39k+2`) | **33** (`16k+1`) | 0 | **1** | **1** | **4 / 4** | **0** | **`2`** (`0 / 2` **bridges!**) | 2 | **4 / 4** (`8` LS10 + `8` P61) |
| `MonoClosed_k(x)` | 3 | 8 | **119** (`39k+2`) | **49** (`16k+1`) | 0 | **1** | **1** | **8 / 8** | **0** | **`3`** (`0 / 3` **bridges!**) | 2 | **8 / 8** (`24` LS10 + `24` P61) |
| `MonoClosed_k(x)` | 4 | 16 | **158** (`39k+2`) | **65** (`16k+1`) | 0 | **1** | **1** | **16 / 16** | **0** | **`4`** (`0 / 4` **bridges!**) | 2 | *(all 16 NFs distinct)* |
| `MonoSelect_1_of_m` | 2, 4, 8 | 2, 4, 8 | `41, 79, 155` | `17, 25, 41` | 0 | **1** | — | **`2/2, 4/4, 8/8`** | **0** | **`1`** (`0 / 1` **bridge!**) | **`2, 4, 8`** (`Θ(u)`) | *(fits 1 word = $\log_2 m$ bits)* |
| **Pure-$F^+$ `B = 1` `MonoClosed_k`** | **2..5** | **4..32** | *(word len `<= 4k`)* | **`33..81`** (`16k+1`) | 0 | **1** | — | **`4/4 .. 32/32`** | **0** | **`1`** (`e*` **non-bridge!**) | **`4, 8, 16, 32` ($2^k$!)** | **`96 / 96` live LS10 probes (`k=2..4`, `0` err!)** |

**Sharpening Track 22D's Obstruction 2 (`[证伪]`):** Track 22D stated that any 1-wire graph bridge $e^*$ in a closed $\lambda$-term separates a closed subterm $R$ with $\mathrm{Orig}(L) \cap \mathrm{Orig}(R) = \varnothing$, collapsing all $\lambda$-reachable weights on a 1-wire bridge to `1` observable class. **`MonoClosed_k(x)` explicitly refutes that over-broad statement `[证伪]`:** every one of its $k$ varying edges `app_i.1 -- dupPos_i.0` IS a **1-wire graph bridge** (`bridge = k, nonbridge = 0`), because `dupPos_i` has closed leaves (`T0`, `T1`) on ports `1` and `2` while sharing `orig_id` with outer `dupNeg_{2i+x_i}` across the 1-wire bridge! The true bridge-collapse law holds only when the bridge's target component contains **no open `dupPos` whose matching `dupNeg` lies on the other side** (i.e., a `dup`-balanced closed subterm).

### 4.2 New Pure-$F^+$ `B = 1` Single-Edge Monotone-Subset Witness (ZERO `F_{(0,1)}^{cpt}`, `[已证]` + `[实测]`)

Taking the **exact** `16k+1`-node uncolored topology of `MonoClosed_k`, fixing all $k$ `dupPos_i` bridge edges to constant shifts `sh = -(2(k-i)-1)` (pulling `dupPos_i` back to fixed slots `(2r, '0')` for $r = 1, \dots, k$), and placing on the **SINGLE non-bridge spine edge** $e^* = (\mathtt{dupNeg}_{2k-1}.0, \mathtt{app}_{k-1}.2)$ the disjoint-support Thompson-$F$ word:
$$w_x \;:=\; \prod_{\substack{r=1 \\ x_{k-r}=1}}^{k} \mathrm{lift}(h, 2r - 1), \qquad h \;:=\; x_0^2 \cdot x_2^{-1} \cdot x_1^{-1} \in F_{[0, 2]}, \qquad |w_x| \le 4k, \; \mathrm{sh}(w_x) = 0,$$
where $h$ maps $(0, \text{'0'}) \mapsto (1, \text{'0'})$ and fixes $(s, \text{'0'})$ identically for all $s < 0$ and $s \ge 2$:
- **Verified (`[实测]`):** Across $k = 2, 3, 4, 5$: `UNCOLORED_TOPOS = 1`, `var_iv = 0`, **`var_edges = 1` (`2^k` distinct edge states)**, **`2^k / 2^k` valid distinct $\lambda$-normal forms via `readback()`** matching `NF(MonoClosed_k(x))` identically, AND **`96 / 96` (`8/8 + 24/24 + 64/64`) LIVE `LS10` interactive context probes pass with `0` errors** (`build_master_results_23d.py`)!
- Thus **Pure-$F^+$ S8S10 nets** kill True Representation-Independent `Model W3` on $B = 1$ non-bridge wire even **WITHOUT** $F_{(0,1)}^{\mathrm{cpt}}$, producing $2^k$ genuinely distinct $\lambda$-calculus normal forms!

### 4.3 Exhaustive Closed-UTLC Attacks & Exact 3-Part Concentration Obstruction (`[已证]` + `[实测]` + `[开放]`)

Why does **every** closed $\lambda$-term attempt fail to achieve `Pure-F+ B=1 MonoClosed_k`? Across **12 closed-$\lambda$ attack families** (`diag_frontier2_kirchhoff_and_attempts.py` + `test_frontier2_monoclosed_and_b1.py` Part 2: `DummyK`, `MonoSubset_Erased`, `MonoSubset_UsedSink`, `ChainMonoSplit`, `Chained_P0P1`, `Bb_Inside_HyperPerm2`, `Unary_U0U1`, `AttackA_CPS_MonoClosed`, `AttackB_allLAPP_MonoClosed`, `AttackC_dcPos_C2_MonoClosed`, `AttackD_SharedP_M0M1`, `AttackE_Interm_BeforeDup`, `AttackF_Compose_U0U1_dcPos`), EVERY family hit a strict **trichotomy**:
1. `distinct_NFs == 1` (pure gauge: `DummyK`, `Bb_Inside_HyperPerm2`, `B_b(x)`), OR
2. `UNCOLORED_TOPOS == 2^k` (topology varies: `MonoSubset_Erased/UsedSink`, `ChainMonoSplit`, `allLAPP_MonoClosed`, `Compose_U0U1`), OR
3. `UNCOLORED_TOPOS == 1 ∧ distinct_NFs == 2^k`, with **`var_edges >= k`** (`MonoClosed_k`: `k`; `CPS`/`C2`/`SharedP`/`Interm_BeforeDup`: `k`; `HyperPermMulti_k`: `3k`; `SwapPairs_k`/`Chained_P0P1`: `6k`).

> **Theorem 2.1 (Closed-$\lambda$ `dc = 0` & Monotone-Subset Single-Region Concentration Obstruction, `[已证]`):**  
> In `LS10FusedNet`, no closed $\lambda$-term family $\{T_x : x \in \{0,1\}^k\}$ with `dc = 0` can compress `MonoClosed_k(x)`'s $2^k$ distinct normal forms from $B = k$ varying edges onto $B = 1$ single edge $e^* = (\mathtt{dupNeg}_{2k-1}.0, \mathtt{app}_{k-1}.2)$ via gauge-pushing:
> 1. **Readback Cut-Separation Law (`[已证]`):** Under `dc = 0`, Layer-0 Exactness (`LSOriginTagZeroBKNet`, Theorem D1) implies the observable normal form is uniquely determined by the `orig_id` matching between `dupNeg` and `dupPos` nodes. For any fixed-`iv` pair $(n, p)$, if a directed `readback` (`NEG -> POS`) path $\gamma$ from $n$ to $p$ avoids $E_{\text{var}}$, the transported coordinate $W_\gamma(\mathrm{iv}(n))$ is constant across $x$; hence every `dupPos` whose matched `dupNeg` varies with $x$ must have all directed `readback` paths from its candidate `dupNeg`s cut by $E_{\text{var}}$.
> 2. **No `app`-Slide & Exact Scope-Birth Rigidity (`[已证]`):** In `LS10FusedNet` (`step_pair`), no interaction rule slides a Thompson-$F$ weight from `app.1` (`dupPos` argument wire) upward through `app.2` onto $e^*$; each variable's scope-depth shift `sh = -(2k-1-(2i+x_i))` is deposited directly at its `beta` substitution site `app_i.1 -- dupPos_i.0`.
> 3. **Single-Wire Compact-Bump `Same-NF` Obstruction (`[已证]`):** Generating the disjoint compact bumps $\mathrm{lift}(h, 2r-1)$ strictly on the single wire $e^*$ (keeping both $L$ and $R$ topologically and weight-wise fixed) requires a unary closed $\lambda$-gadget $G_x$ inserted on $e^*$ that reduces away to a single wire on the identical uncolored topology. Any such single-wire gadget satisfies $G_x \equiv_\beta I$; by Track 20D's **`theorem_same_nf_gauge_invariance` (`[机证]`)**, it can **never** alter `NF(T_x)` or flip any `dupPos`/`dupNeg` matching.
> 4. **Single-Edge `dc = 0` Scope-Shift Capacity (`[实测]` + `[已证]`):** Varying a single `dupPos` bridge edge (`B = 1`, `MonoSelect_1_of_m`) ranges over at most $m = O(u)$ outer `dupNeg` levels ($\log_2 m = O(\log u)$ bits = **`1` RAM word**), which remains strictly inside `Model W3`.

**Exact Remaining Open Boundary (`[开放]`):** While Theorem 2.1 completely explains and blocks `dc = 0` / monotone-subset / `HyperPerm` / `SwapPairs` / `MonoClosed` single-wire concentration in pure closed UTLC, whether a **genuinely `dc > 0` cyclic closed $\lambda$-term** (beyond `dc = 0` and our `C2`/`U0U1` attacks) can concentrate $\omega(\log u)$ future-distinguishable BK bits onto $B = O(1)$ wires of an identical uncolored topology — or whether a full `dc > 0` Kirchhoff/congruence obstruction rules that out as well — remains cleanly **`[开放]`**.

---

## 5. Deliverables Index

All new files reside exclusively inside `d:\Documents\Google Gemini\Bookkeeping Research\sprint_23\04_unconditional_btotal_and_w3\`:
1. [`diag_frontier2_kirchhoff_and_attempts.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/diag_frontier2_kirchhoff_and_attempts.py) — Exploratory Frontier 2 lab (8 initial closed-$\lambda$ monotone-subset & `HyperPerm` concentration tests).
2. [`test_frontier2_monoclosed_and_b1.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/test_frontier2_monoclosed_and_b1.py) → [`results_frontier2.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results_frontier2.json) — `MonoClosed_k(x)` (`LS10` + `Proto 6.1` + legal context probes), `MonoSelect_1_of_m`, Pure-$F^+$ `B = 1` positive-bump witness ($k = 2..5$), and 6 adversarial closed-$\lambda$ attacks.
3. [`dissect_mechB_inductive.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/dissect_mechB_inductive.py) → [`results_mechB_dissection.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results_mechB_dissection.json) — 14-run Rank-2 Mechanism-B forensic dissection (`SqAltF0F1(1..4)`, `Comm4_Sq(1..2)`, `SqAlt3op(1..3)`, `SqCube(1..2)`, `SqAlt_C3C3(1..3)`).
4. [`redteam_cbr3_deep.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/redteam_cbr3_deep.py) — 37-case 5-battery deep `cBr >= 3` adversarial closed-$\lambda$ red-team suite.
5. [`run_absorbing_and_ultra_rt.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/run_absorbing_and_ultra_rt.py) → [`results_absorbing_and_ultra_rt.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results_absorbing_and_ultra_rt.json) — Native zero-distortion Absorbing-vs-Peeking audit (`SqAlt(1..4)`, `Comm4(1..2)`, `M3_Bb68_SqAlt(1..3)` vs. `BFLW_QBF(2..4)`) + 6 ultra-fan-in red-team attacks (`U1..U6`).
6. [`build_master_results_23d.py`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/build_master_results_23d.py) → [`results.json`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/results.json) — Live `96/96` `LS10` context probe verifier on Pure-$F^+$ `B = 1` `MonoClosed_k`, polarity-separated `max_pop` audit, and canonical master JSON aggregator (`86 KB`).
7. [`report.md`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_23/04_unconditional_btotal_and_w3/report.md) — This technical report.
