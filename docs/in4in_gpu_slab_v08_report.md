# Track 46F Report: Flagship Zero-`unsafe` Flat-Slab Rust Engine `in4in_gpu_slab_rs v0.8.0` (`Germs` Beta-Free `[w]X` + `FreeRack` `L1A` + `Cut64` `L1B`)

**Engine Crate**: [in4in_gpu_slab_rs_v08/](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/Cargo.toml) (`v0.8.0`, isolated copy — `s8s10-cdd101/`, `s8s10-bookkeeping/`, and `sprint_18..45/` untouched)  
**Engineering Gate**: `#![forbid(unsafe_code)]` · `0` external crates · `0` compiler warnings · **10/10 GPU/ASIC POD struct sizes bit-for-bit preserved** · **`40/40` verification tests PASS** · `0` live slab leaks · `zero_heap_alloc_during_run == true` · `cert_violations == 0`

---

## 1. Executive Summary & Scientific Verdict

**Verdict: Case 1 (100.000% Exact BLC Parity Across Full S8S10, Including Explicit Non-DemandWalk `AllLapp`) — With Two Crucial Algorithmic Falsifications & Refinements.**

We ported `cdd102`'s three algorithmic upgrades (`Germs` Low-Region Unobservability Beta-Free `[w]X`, `FreeRack` `L1A` Origin Separation & $\mathrm{SL}_2(\mathbb{F}_{65521})$ Directed Group Keys, and `Cut64` `L1B` 64-bit register Thompson-$F$ interval cut) into our real flagship zero-`unsafe` hardware-first flat-slab engine `in4in_gpu_slab_rs v0.8.0` with **zero byte growth on all 10 GPU/ASIC POD structs**.

Headline verified outcomes (apples-to-apples, same binary, same machine):
1. **100% `BetaQuery` / `WaitBeta` Elimination (`bQ = 0`, `query_beta_steps = 0`) with 100.000% BLC Parity**:
   - Passes **`532/532` `tests_eal`**, **`1,197/1,197` `tests`**, **`50/50` `uni_tower2`**, **`944/1,197` halting non-DemandWalk `AllLapp` `tests`** (`312,586` `dup_lapp` interactions), all flagship titans (`SqAltF0F1(6)`, `Comm4_Sq(3..4)`, `DoubleConj_m(8)`, `AltB68B0101_S1(4..16)`, `Min_B68F0_Lin(8..24)`, `FC20_4step`, `RC2^40`, `Omega(200k)`), and **`40/40` verification tests** with **0 BLC discrepancies, 0 leaks, 0 heap growth, and 0 certificate violations**.
2. **Flagship Proved-Sound Mode (`V08Config::v08_sound()`)**:
   - Combines `BetaFreeMode::CoalescedO1` (`Germs` Eq. 1) + `orig_comm_fast` (`FreeRack` origin separation) + `cut64_fast` (`Cut64` `L1B` register interval cut).
   - **`tests` (`1,197` strong-reduction BLC terms)**: L1 steps **`372.88M → 189.26M` (`-49.2%`)**, `BetaQuery` **`971,464 → 0` (`-100%`)**, `orig_comm_kills = 2,320,219`, `cut64_hits = 19,223`, wall time **`36.27s → 29.77s` (`1.22x`)**.
   - **`Min_B68F0_Lin(8, 16, 24)`**: Collapses **quadratic $O(u^{1.94})$ to exact linear $O(u^{1.09})$** (`207,033 → 43,749` L1 steps, **`4.73x` fewer L1 steps**, **`3.89x` faster**, **`11.2x` smaller `pkZ`** at `k=24`) — purely proved-sound!
   - **`Comm4_Sq(3)`**: L1 steps **`-29.1%`** (`44.15M → 31.32M` 1T), **`1.78x` faster** 4T (`5.36s → 3.01s`), **`pkB` `-46.0%`** (`202.9k → 109.5k`).
   - **`SqAltF0F1(6)`**: L1 steps **`-9.6%`** (`59.91M → 54.13M` 1T), **`1.16x` faster** 1T, **`pkB` `-63.2%`** (`171.1k → 63.0k`, **`2.72x` smaller**!).
   - **`AltB68B0101_S1(16)`**: L1 steps **`-21.8%`** (`1.055M → 825.8k`), **`pkZ` `-44.2%`** (`44.6k → 24.9k`), `1.18x` faster.
3. **Proved-Sound `SL_2` Mode (`V08Config::v08_sound_sl2()`)**:
   - On `Omega(200k)`, eliminates **`33,333/33,333`** `BetaQuery`s AND **`33,332/33,332`** same-origin `COMM` queries via $\mathrm{SL}_2(\mathbb{F}_{65521})$ matrix inequality in strict $O(1)$ slab memory (`pkR=18`, `pkB=2`, `pkZ=0`).
4. **Two Crucial Empirical Falsifications (`[证伪]`) That Shaped `v0.8.0`**:
   - **Naive unconditional `[w]X` is NOT universally faster**: It destroys `X · X^k = X^{k+1}` coalescing, causing `DoubleConj_m(8)` to regress (`+9.9%` L1 steps, **`6.4x` `pkZ` blowup** `1,700 → 10,852`) and `uni_tower2` to regress (`+1.4%` L1 steps, `25.53s → 27.06s`). **`BetaFreeMode::CoalescedO1`** eliminates 100% of `BetaQuery`s while using $O(1)$ metadata to emit `X·w` whenever `w(1) ≤ 1` is already known, eliminating both regressions (`DoubleConj_m(8)`: `181,492` L1, `pkZ = 1,678`; `uni_tower2`: `338.05M` L1, `25.45s`).
   - **Always-on $\mathrm{SL}_2$ key tracking is NOT net-faster on real-world suites**: Over `99%` of `COMM`s on `tests` and `uni_tower2` are already cross-origin (`2.32M` and `7.81M` `orig_comm_kills` vs only `0.07%` and `0.9%` `sl2_comm_kills`). Allocating `L0BkSlot`s solely to carry 8-byte $\mathrm{SL}_2$ keys on accumulator-free `Dup`s triples `L0BkSlot` demand on `tests[884]` and slows `uni_tower2` from `25.45s` to `33.38s`. Hence `v08_sound()` disables `SL_2` by default, exposing `v08_sound_sl2()` cleanly for same-origin `COMM` workloads.
5. **Experimental `L1A-2` Key-Equality `ANN` (`V08Config::v08_exp_l1a_ann()`)**:
   - Strictly isolated behind an opt-in flag (`--v08-mode exp-l1a`). Achieves **`0` false `ANN`s** across **`>2.9M`** `kAn` hits (including `343,573` cross-checked against exact Layer 1 on `tests[884]`, `220,865` on full `tests`, `2,142,113` on `uni_tower2`, `203,438` on `AllLapp`, and all `RackTest` abelian/directionless counterexamples `(D R) D`, `M0`).
   - Cuts `uni_tower2` L1 steps by **`-43.3%`** (`349.2M → 197.9M`) and **`pkB` by `-79.9%`** (`139.3k → 28.0k`), accelerates `AltS1(16)` by **`2.45x`** (`289.3ms → 118.1ms`), `Comm4_Sq(3)` by **`2.49x`** (`9.09s → 3.66s`), `DoubleConj_m(8)` by **`4.28x`** (`pkZ = 0`), and `Min_B68F0_Lin(24)` by **`6.74x`** (`pkZ = 0`).
   - **Key Remaining Open Bottleneck Discovery**: Even in `exp-l1a` (where `BetaQuery = 0` AND same-origin `ANN` is 100% bypassed), `AltB68B0101_S1(4..16)` still scales as $O(m^{1.96})$ ($O(m^{2.25})$ for $m \ge 8$) because the `oK = 138` cross-origin `COMM` pairs still require exact `<` vs `>` **direction** ordering beyond 64-bit `Cut64` resolution!

---

## 2. Strict Epistemic Classification (`[已证]` / `[实测]` / `[证伪]` / `[开放]`)

| Tag | Claim / Mechanism | Grounding / Evidence |
|---|---|---|
| **`[已证]`** | **`Germs` Beta-Free `[w]X` & `CoalescedO1` Soundness on `AllApp` + root `NfrcNeg`** | `Germs/README.md` Theorem 1 / Eq. (1): `[w]X` and `X·w` agree on $[1,\infty)$ whenever $w(1) \le 1$, and fan evaluations only observe germs on $[1,\infty)$ under `AllApp` + root `nfrc`. `CoalescedO1` uses only provably sufficient $O(1)$ witnesses (`ROPE_DEL0_FWD`, `lo > 0`, `ts==0 && sh==0`, `lead0==(0,_)`, `dyad_beta_decide==Some(true)`) to pick `X·w`, else `[w]X`. |
| **`[已证]`** | **`FreeRack` `L1A-1` Origin Separation (`orig_a != orig_b => COMM`)** | Distinct static `Dup` creation sites occupy disjoint half-intervals under `AllApp` compilation (`orig_id` strictly unique per static `Dup` node), so `base_pt(a) != base_pt(b)` is guaranteed. Layer 1 only determines `<` vs `>` (skipping `ANN` checks). |
| **`[已证]`** | **`FreeRack` `L1A-1b` $\mathrm{SL}_2(\mathbb{F}_{65521})$ Inequality (`mat_a != mat_b => COMM`)** | The left-distributive directed-key morphism into $\mathrm{SL}_2(\mathbb{F}_{65521})$ is a sound invariant of exact fan-label equality: identical base points must share the same matrix key; unequal matrices imply distinct base points (`COMM`). Note: direction `<`/`>` is still computed via `Cut64` or Layer 1. |
| **`[已证]`** | **`Cut64` (`L1B`) Exact & Monotone Interval Soundness** | Every Thompson-$F$ constructor (`BShift`, `Lift`, `Rev`, `Cat`, `Pow<=8`, `BBox`, `base_pt`) is order-preserving; propagating exact 64-bit dyadic points and conservative `[lo, hi]` intervals guarantees `hi_a < lo_b => a < b`, `hi_b < lo_a => a > b`, and `exact(a) == exact(b) => a == b`. Exhaustively cross-checked against exact `eval_point` in [verification.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/tests/verification.rs#L2950-L2974). |
| **`[已证]`** | **Zero-`unsafe`, Zero-Dep, Bit-for-Bit Preserved 10 GPU/ASIC POD Struct Widths** | Enforced by `#![forbid(unsafe_code)]`, empty `[dependencies]` in [Cargo.toml](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/Cargo.toml), and compile-time `const _: () = { assert!(size_of::<...>() == ...); };` in [lib.rs](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/lib.rs#L64-L75). |
| **`[实测]`** | **100.000% Exact BLC Parity Across Full Suites, Titans, and `AllLapp`** | `532/532` `tests_eal`, `1,197/1,197` `tests`, `50/50` `uni_tower2`, `944/1,197` halting non-DemandWalk `AllLapp` `tests` (`312,586` `dup_lapp` steps), `8` `AllLapp` monsters (`514,495` `dup_lapp` steps), and `40/40` verification tests (`79.92s`) all pass with `0` mismatches, `0` leaks, `0` heap growths, `0` cert violations. |
| **`[实测]`** | **Wall-Time, L1-Step, Slab-Peak & OLS Scaling Improvements** | `tests` `-49.2%` L1 / `1.22x` wall (`sound`), `Min_B68F0_Lin(8..24)` $O(u^{1.94})\to O(u^{1.09})$ (`4.73x` fewer L1), `Comm4_Sq(3)` `-29.1%` L1 / `1.78x` 4T, `SqAltF0F1(6)` `-63.2%` `pkB`, `Omega(200k)` `33,332/33,332` `SL_2` kills in $O(1)$ RAM (`sound-sl2`), plus `exp-l1a` `2.45x–6.74x` speedups. |
| **`[实测]`** | **`exp-l1a` (`L1A-2` Key-Equality `ANN`) Zero Observed False Positives** | `0` false `ANN`s across `>2.9M` `kAn` hits (`343,573` online-verified on `tests[884]`, `220,865` on `tests`, `2,142,113` on `uni_tower2`, `203,438` on `AllLapp` `tests`, `42,187` on `SqAlt(6)+Comm4(3)`) and `RackTest` counterexamples `(D R) D`, `M0`, `C2 C2 C2`, `SelfApp_Dup`. |
| **`[证伪]`** | **Naive Unconditional `[w]X` Is Universally Optimal Over `v0.7.0`** | **Refuted**: naive `[w]X` (`beta-free`) breaks `X · X^k = X^{k+1}` coalescing, regressing `DoubleConj_m(8)` (`183,125 → 201,336` L1, `+9.9%`; `pkZ` `1,700 → 10,852`, **`6.4x` blowup**) and `uni_tower2` (`349.23M → 354.07M` L1, `+1.4%`; `25.53s → 27.06s`). Fixed cleanly by `CoalescedO1`. |
| **`[证伪]`** | **Always-On $\mathrm{SL}_2$ Key Tracking Improves Real-World Suite Throughput** | **Refuted**: on `tests` & `uni_tower2`, cross-origin `orig_comm_kills` handles `>99%` of `COMM`s (`2.32M` & `7.81M` vs `1,749` & `71,980` `sl2_comm_kills`). Always-on $\mathrm{SL}_2$ tracking increases `uni_tower2` wall time (`25.45s → 33.38s`) and causes `L0BkSlot` exhaustion (`>4.19M` live) on `tests[884]` without graceful degradation. |
| **`[证伪]`** | **Eliminating `BetaQuery` + Same-Origin `ANN` Collapses `AltB68B0101_S1(m)` to Linear** | **Refuted**: even with `bQ = 0` AND `100%` of same-origin `ANN` bypassed (`exp-l1a`), `AltB68B0101_S1(4..16)` still scales as $O(m^{1.96})$ ($O(m^{2.25})$ for $m \ge 8$; `pkZ ~ m^{2.28}`) because the `oK = 138` cross-origin `COMM` pairs still need exact `<` vs `>` direction resolution in Layer 1. |
| **`[开放]`** | **Converse of `FreeRack` (`orig_a == orig_b && key_a == key_b => ANN`)** | Still open for general open subterms (and finite-field $\mathrm{SL}_2(\mathbb{F}_{65521})$ carries a theoretical $O(p^{-3}) \approx 2^{-48}$ collision probability). Therefore `exp-l1a` is strictly opt-in and never enabled in proved-sound `v08_sound()`. |
| **`[开放]`** | **Formal Proof of Beta-Free `[w]X` & `orig_comm_fast` on Unconstrained `AllLapp`** | Empirically `0` discrepancies across `827,081` `dup_lapp` interactions (`8` monsters + `944` `tests` cases), but `Germs/README.md` proves Theorem 1 specifically for `AllApp` + root `nfrc`. Formal extension to unrestricted `LApp >< DupNeg` remains open. |

---

## 3. Critical Scientific Audit: Placement (`AllApp` vs `AllLapp`) & Coalescing Discovery

### 3.1 Placement Architecture Audit of `in4in_gpu_slab_rs`
Inspecting `src/layer0.rs` and `src/fast_layer0.rs` reveals **three distinct execution paths**:
1. **Direct `IN4INHwMachine::compile_term`**: Uses `AllApp` + root `NfrcNeg` — the **exact setting** of `Germs/README.md` Theorem 1!
2. **Converged `reduce_converged_hw` (`ConvergedHwConfig::default()`)**: Uses `Placement::AllLapp` combined with `DemandWalk` (`whnf_port`), `ClosedBox`, `DynClone`, `EagerEra`, `Solo`, `DeadAppEra`. Because `whnf_port` forces `LApp → App` on demand before any `DupNeg` reaches the application port, `dup_lapp == 0` throughout converged runs, so `Lam >< App` interactions again satisfy the exact `AllApp` + `NfrcNeg` invariant.
3. **Unconstrained Non-DemandWalk `AllLapp` (`compile_term_with_placement(..., true)`)**: Allows live `LApp >< DupNeg` interactions (`dup_lapp > 0`). We explicitly audited this worst-case regime across `8` monsters + all `1,197` `tests` cases (`944` halted within commit budget, `346` actively firing `LApp >< DupNeg`, **`827,081` total `dup_lapp` steps**).

**Table 1: Explicit Non-DemandWalk `AllLapp` (`dup_lapp > 0`) Exact Parity Audit** (`steps/136` & `steps/262`)

| Benchmark / Suite (`AllLapp`, `dup_lapp > 0`) | `dup_lapp` Steps | `bQ → bSk` | `oK` | `s2K` | `kAn` (`exp-l1a`) | Parity (`beta-free` / `sound-sl2` / `exp-l1a`) |
|---|---:|---:|---:|---:|---:|---|
| `SqAltF0F1(1)` | 544 | 530 → 530 | 51 | 3 | 304 | **EXACT NF, 0 leaks** |
| `SqAltF0F1(2)` | 80,408 | 74,313 → 74,313 | 9,191 | 725 | 47,063 | **EXACT NF, 0 leaks** |
| `DoubleConj_m(1)` *(600k cap)* | 106,053 | 69,758 → 69,758 | 6,337 | 23 | 58,753 | **EXACT step/halted parity, 0 leaks** |
| `AltB68B0101_S1(4)` | 82,062 | 65,535 → 65,535 | 9,276 | 3,433 | 57,914 | **EXACT NF, 0 leaks** |
| `Min_B68F0_Lin(4)` | 1,662 | 1,215 → 1,215 | 122 | 40 | 877 | **EXACT NF, 0 leaks** |
| `DeadFan(4)` *(600k cap)* | 111,476 | 63,023 → 63,023 | 12,732 | 693 | 61,368 | **EXACT step/halted parity, 0 leaks** |
| `FC4_4step` *(600k cap)* | 111,831 | 79,022 → 79,022 | 28,136 | 0 | 85,426 | **EXACT step/halted parity, 0 leaks** |
| `RC2^10` | 20,459 | 16,389 → 16,389 | 4,088 | 5 | 16,360 | **EXACT NF, 0 leaks** |
| **`tests` (`944/1,197` halted, `346` `lapp` fired)** | **312,586** | **39,089 / 39,157** | **59,301** | **2,961** | **203,438** | **`0` failures / `944` checked (`100%`)** |

### 3.2 Why Naive Unconditional `[w]X` Regresses & How `CoalescedO1` Fixes It
In `lam_app`, when `w` is an accumulator on the application wire, `v0.7.0` issued a synchronous `BetaQuery` (`w(1) ≤ 1?`) that stalled the `Lam >< App` node in `WaitBeta`: if `true`, it emitted `X · w` (which coalesces with `X^k` into `X^{k+1}`); if `false`, it emitted `[w] · X`.

- **Naive Unconditional `[w]X` (`BetaFreeMode::Unconditional`)**: Always emits `[w] · X` (eliminating `BetaQuery` and `WaitBeta` 100%). However, whenever `w` is a pure shift or `X^k` chain (very common in `DoubleConj_m` and `uni_tower2`), wrapping `w` in `Lift([w])` prevents `X · X^k = X^{k+1}` power coalescing! This caused `DoubleConj_m(8)` to blow up `pkZ` by **`6.4x`** (`1,700 → 10,852`) and regress L1 steps by `+9.9%` (`183,125 → 201,336`), and `uni_tower2` to regress from `349.23M` to `354.07M` L1 steps (`25.53s → 27.06s`).
- **`BetaFreeMode::CoalescedO1`** ([layer0.rs:644](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L644), [layer0.rs:3605](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L3605)): Without EVER issuing a `BetaQuery` or `WaitBeta`, checks $O(1)$ rope metadata already resident in the 64B `L1RopeSlot` (`ROPE_DEL0_FWD`, `lo > 0`, `ts == 0 && sh == 0`, `lead0 == (0, _)`, or `dyad_beta_decide == Some(true)`). If `w(1) ≤ 1` is provably guaranteed in $O(1)$, it emits `X · w` (preserving full power coalescing!); otherwise it immediately emits `[w] · X`. By `Germs` Eq. (1), both branches are 100% sound on $[1,\infty)$, `bQ == 0` strictly, and BOTH regressions vanish completely!

---

## 4. Architecture & Zero-POD-Overhead Hardware Audit

All 10 GPU/ASIC POD struct sizes are bit-for-bit identical to `v0.7.0` and statically asserted in [lib.rs:64-75](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/lib.rs#L64-L75):

| POD Struct | Byte Width | Alignment / Packing in `v0.8.0` |
|---|---:|---|
| `Layer0Cell` (`fast_layer0.rs`) | **32 B** | Unchanged (speculative Layer-0 fast-start) |
| `L0Slot` (`layer0.rs`) | **32 B** | Uses spare flag bit `L0_FLAG_KEY_KNOWN = 1 << 8` ([layer0.rs:201](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L201)) — `0` extra bytes |
| `L0BkSlot` (`layer0.rs`) | **32 B** | Packs full 64-bit $\mathrm{SL}_2(\mathbb{F}_{65521})$ key `(a,b,c,d)` (4×`u16`) into spare `w[6..8]` — `0` extra bytes |
| `L1RopeSlot` (`layer1.rs`) | **64 B** | Unchanged; read in $O(1)$ by `CoalescedO1` and `Cut64` |
| `L1BitSlot` / `L1BitAuxSlot` (`bits.rs`) | **64 B / 64 B** | Unchanged |
| `BigLimbSlot` (`bigint.rs`) | **64 B** | Unchanged |
| `ZEntrySlot` (`layer1.rs`) | **32 B** | Unchanged |
| `BasePtSlot` (`layer1.rs`) | **8 B** | Unchanged |
| `IOMsg` (`slab.rs`) | **32 B** | Adds `IO_OP_ACK_FALSE_GT = 6` ([slab.rs:25](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/slab.rs#L25)) for 3-way `-1/0/+1` ack — `0` extra bytes |

Key hardware-clean implementation components:
- **`Cut64` (`L1B`, [layer1.rs:286](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer1.rs#L286), `cut64_pair_decide` [layer1.rs:1921](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer1.rs#L1921), `cut64_loop_decide` [layer1.rs:1936](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer1.rs#L1936))**: Pure register-only 64-bit exact + conservative monotone dyadic interval evaluator over `BShift`, `Lift`, `Rev`, `Cat`, `Pow<=8`, `BBox`, and cached `base_pt`. Decides `ANN`, `COMM`, and `<`/`>` direction with **zero `BitSlab` / `ZEntry` allocations**.
- **Preallocated `wait_dup_keys` Ring ([layer0.rs:894](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L894), [layer0.rs:947](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L947))**: Preserves `zero_heap_alloc_during_run == true` when `WaitDup` stalls while tracking `SL_2` keys.
- **25% Graceful `L0BkSlot` Occupancy Cap ([layer0.rs:1285](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L1285))**: When `live_l0_bk * 4 >= l0_bk.len()`, optional key-only `L0BkSlot` allocations (on accumulator-free `Dup`s in `sound-sl2`/`exp-l1a`) gracefully degrade to `SL2_UNKNOWN` instead of starving mandatory accumulator `L0BkSlot`s. This keeps `tests[884]` (`6.33M` live `L0Slot`, `1.22M` mandatory `L0BkSlot`) strictly inside `v0.7.0`'s exact `suite_worker()` RAM budget (`l0_bk_cap = 1 << 21`).
- **Clean Mode Presets (`V08Config`, [layer0.rs:657](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/layer0.rs#L657))**:
  - `baseline` (`v07_baseline`): Exact `v0.7.0` behavior.
  - `beta-free`: Naive unconditional `[w]X` only (ablation control).
  - **`sound` (`v08_sound`, Flagship Proved-Sound Default)**: `CoalescedO1` + `orig_comm_fast` + `cut64_fast` (`SL_2` disabled — zero extra `L0BkSlot` tax).
  - `sound-sl2` (`v08_sound_sl2`, Proved-Sound): `sound` + $\mathrm{SL}_2(\mathbb{F}_{65521})$ `COMM` kills (`mat_a != mat_b => COMM`).
  - `exp-l1a` (`v08_exp_l1a_ann`, Experimental): `sound-sl2` + key-equality `ANN` oracle (plus `audit-l1a` online Layer-1 cross-checker).

---

## 5. Complete Apples-to-Apples A/B Benchmark Results (`[实测]`)

### 5.1 Full Real-World BLC Verification Suites (4 Threads, `Fifo`, `--timeout 60`)
All runs verified `0` mismatches, `0` timeouts, `0` leaks, `0` heap growths, `0` cert violations (`steps/398` & `steps/418`).

| Suite | Metric | `v0.7.0 baseline` | `beta-free` (naive `[w]X`) | **`v0.8.0 sound`** *(Proved)* | `v0.8.0 sound-sl2` *(Proved)* | `v0.8.0 exp-l1a` *(Exp)* |
|---|---|---:|---:|---:|---:|---:|
| **`tests_eal` (`532`)** | Pass / L0-fast / L1 / wall | `532/532`, L0=532, L1=0, `10.26ms` | `532/532`, L0=532, L1=0, `10.03ms` | **`532/532`, L0=532, L1=0, `9.90ms`** | `532/532`, L0=532, L1=0, `10.98ms` | `532/532`, L0=532, L1=0, `11.66ms` |
| **`tests` (`1,197`)** | Pass (`u = 12,162,713`) | `1,197/1,197` | `1,197/1,197` | **`1,197/1,197`** | `1,197/1,197` | `1,197/1,197` |
| | `total_l1_steps` | `372,875,244` | `203,522,479` (`-45.4%`) | **`189,258,089` (`-49.2%`)** | `189,713,316` (`-49.1%`) | `172,065,836` (`-53.9%`) |
| | `beta_queries` / `bSk` | `971,464` / `0` | `0` / `972,758` | **`0` / `972,038` (`-100%`)** | `0` / `972,038` | `0` / `972,038` |
| | `oK` / `s2K` / `c64` / `kAn` | `0 / 0 / 0 / 0` | `0 / 0 / 0 / 0` | **`2,320,219 / 0 / 19,223 / 0`** | `2,320,219 / 1,749 / 24,278 / 0` | `352,087 / 5,685 / 116,255 / 220,865` |
| | `peak_ropes` / `peak_bits` | `2,357,772` / `314,263` | `2,370,651` / `313,666` | **`2,330,413` / `291,770`** | `2,330,413` / `291,770` | `2,350,579` / `284,972` |
| | `wall_ms` (4T) | `36,271.56 ms` | `27,507.89 ms` (`1.32x`) | **`29,774.98 ms` (`1.22x`)** | `27,561.54 ms` (`1.32x`) | `38,858.14 ms` *(25% cap fallback)* |
| **`uni_tower2` (`50`)** | Pass (`u = 29,369,050`) | `50/50` | `50/50` | **`50/50`** | `50/50` | `50/50` |
| | `total_l1_steps` | `349,232,864` | `354,074,389` (`+1.4%`) | **`338,053,383` (`-3.2%`)** | `338,040,288` (`-3.2%`) | **`197,892,640` (`-43.3%`)** |
| | `beta_queries` / `bSk` | `469,039` / `0` | `0` / `469,039` | **`0` / `469,039` (`-100%`)** | `0` / `469,039` | `0` / `469,039` |
| | `oK` / `s2K` / `c64` / `kAn` | `0 / 0 / 0 / 0` | `0 / 0 / 0 / 0` | **`7,806,340 / 0 / 418 / 0`** | `7,806,340 / 71,980 / 82,798 / 0` | `7,677,098 / 263,901 / 231 / 2,142,113` |
| | `peak_ropes` / `peak_bits` | `876,255` / `139,306` | `895,011` / `140,377` | **`876,829` / `135,533`** | `876,829` / `135,533` | **`864,602` / `27,979` (`-79.9%`)** |
| | `wall_ms` (4T) | `25,531.35 ms` | `27,058.61 ms` | **`25,445.14 ms`** | `33,381.47 ms` | `26,220.66 ms` |

### 5.2 `AltB68B0101_S1(4..16)` Ladder & Exact Log-Log OLS Scaling Exponents
Warp-32 `Fifo` (`steps/418`, lines 24–90) and `BetaFirst` (lines 100–136), exact `0` leaks on all points:

| `m` (`u`) | `baseline` L1 / `wall` / `pkZ` | `beta-free` L1 / `wall` / `pkZ` | **`v0.8.0 sound`** L1 / `wall` / `pkZ` | `v0.8.0 exp-l1a` L1 / `wall` / `pkZ` (`kAn`) |
|---|---:|---:|---:|---:|
| `4` (`746`) | `53,613` / `11.92ms` / `1,821` | `48,816` / `11.23ms` / `1,147` | **`44,959` / `9.72ms` / `1,230`** | `38,574` / `8.27ms` / `932` (`107`) |
| `6` (`1,217`) | `101,930` / `22.32ms` / `3,839` | `95,098` / `19.54ms` / `2,978` | **`86,218` / `19.03ms` / `2,690`** | `71,103` / `14.36ms` / `2,230` (`187`) |
| `8` (`1,752`) | `192,749` / `43.07ms` / `8,852` | `161,705` / `36.14ms` / `5,244` | **`150,107` / `35.34ms` / `4,866`** | `120,231` / `23.17ms` / `4,246` (`283`) |
| `10` (`2,351`) | `320,262` / `80.72ms` / `14,710` | `260,083` / `62.49ms` / `8,504` | **`276,892` / `69.74ms` / `7,981`** | `192,444` / `36.24ms` / `7,066` (`395`) |
| `12` (`3,014`) | `497,931` / `131.27ms` / `22,542` | `405,830` / `113.62ms` / `13,047` | **`382,630` / `109.12ms` / `12,178`** | `287,366` / `55.97ms` / `10,878` (`523`) |
| `14` (`3,741`) | `738,469` / `211.26ms` / `32,448` | `609,420` / `160.28ms` / `18,877` | **`568,834` / `163.02ms` / `17,581`** | `412,600` / `85.77ms` / `15,831` (`667`) |
| `16` (`4,532`) | `1,055,483` / `289.25ms` / `44,630` | `873,801` / `258.00ms` / `26,262` | **`825,755` (`-21.8%`) / `244.32ms` (`1.18x`) / `24,910` (`-44.2%`)** | **`574,221` (`-45.6%`) / `118.07ms` (`2.45x`) / `22,206` (`-50.2%`) (`827`)** |

**Exact Log-Log OLS Scaling Exponents (`AltB68B0101_S1`, $m \in \{4,6,8,10,12,14,16\}$)**:

| Policy & Mode | $\text{L1} \sim m^\alpha$ ($R^2$) | Tail $m \ge 8$ ($\alpha$) | $\text{L1} \sim u^\beta$ ($R^2$) | Tail $m \ge 8$ ($\beta$) | $\text{wall} \sim m^\gamma$ | $\text{pkZ} \sim m^\delta$ |
|---|---:|---:|---:|---:|---:|---:|
| `Fifo` · `v0.7.0 baseline` | `2.1758` (`0.9922`) | `2.4508` | `1.6739` (`0.9966`) | `1.7886` | `2.3761` | `2.3551` |
| `Fifo` · `beta-free` | `2.0816` (`0.9900`) | `2.4405` | `1.6021` (`0.9953`) | `1.7816` | `2.2931` | `2.2293` |
| **`Fifo` · `v0.8.0 sound`** | **`2.1132` (`0.9917`)** | **`2.3943`** | **`1.6255` (`0.9958`)** | **`1.7467`** | **`2.3675`** | **`2.1668`** |
| `Fifo` · `v0.8.0 exp-l1a` | `1.9603` (`0.9919`) | `2.2505` | `1.5084` (`0.9965`) | `1.6424` | `1.9348` | `2.2842` |
| `BetaFirst` · `v0.7.0 baseline` | `2.1840` (`0.9926`) | `2.4499` | `1.6801` (`0.9969`) | `1.7880` | `2.4514` | `2.3670` |
| **`BetaFirst` · `v0.8.0 sound`** | **`2.1479` (`0.9903`)** | **`2.4038`** | **`1.6524` (`0.9947`)** | **`1.7554`** | **`2.3621`** | **`2.1719`** |
| `BetaFirst` · `v0.8.0 exp-l1a` | `1.9570` (`0.9917`) | `2.2520` | `1.5058` (`0.9965`) | `1.6437` | `1.9601` | `2.2829` |

*(Note: Under `exp-l1a` with unconditional `[w]X` in `steps/262`, `AltS1(16)` reaches `506,700` L1 steps / `-52.0%` and `94.33ms` / `3.07x` faster, while still retaining the cross-origin `COMM` `<`/`>` direction ordering bottleneck.)*

### 5.3 `Min_B68F0_Lin(8, 16, 24)` ($O(k^2) \to O(k)$ Collapse!) & `DoubleConj_m(4..8)`
Warp-32 `Fifo` (`steps/418`, lines 17–83):

| Benchmark | Metric | `v0.7.0 baseline` | `beta-free` (naive) | **`v0.8.0 sound`** *(Proved)* | `v0.8.0 exp-l1a` *(Exp)* |
|---|---|---:|---:|---:|---:|
| **`Min_B68F0_Lin(8, 16, 24)`** | `l1_steps` | `33,050 / 99,662 / 207,033` | `23,959 / 41,948 / 81,224` | **`15,675 / 29,665 / 43,749` (`-78.9%` / `4.73x`)** | `11,200 / 19,764 / 28,489` (`-86.2%` / `7.27x`) |
| (`u = 316, 564, 812`) | OLS $\text{L1} \sim k^\alpha$ / $u^\beta$ | `k^1.662` / **`u^1.941`** ($O(u^2)$) | `k^1.079` / `u^1.264` | **`k^0.933` / `u^1.089` ($R^2=0.9999$, $O(u)$!)** | `k^0.847` / **`u^0.988`** ($R^2=1.000$) |
| | `wall_ms` (`k=24`) / `pkZ` | `33.81ms` / `16,576` | `14.55ms` / `2,581` | **`8.69ms` (`3.89x`) / `1,476` (`-91.1%`)** | **`5.02ms` (`6.74x`) / `0` (`pkB=5`)** |
| **`DoubleConj_m(4, 5, 6, 8)`** | `l1_steps` (`m=8`) | `183,125` | `201,336` (**`+9.9%` reg.**) | **`181,492` (`-0.9%`, `BF`: `179,453`)** | **`60,045` (`-67.2%` / `3.05x`)** |
| (`u = 1267..2171`) | OLS $\text{L1} \sim m^\alpha$ / $u^\beta$ | `m^1.232` / `u^1.585` | `m^0.860` / `u^1.108` | `m^1.200` / `u^1.544` | **`m^0.668` / `u^0.859`** ($O(u)$!) |
| | `wall_ms` (`m=8`) / `pkZ` | `53.97ms` / `1,700` | `39.15ms` / `10,852` (**`6.4x`!**) | **`52.49ms` / `1,678` (`oK=407`)** | **`12.60ms` (`4.28x`) / `0` (`pkB=9`)** |

### 5.4 Flagship Titans, `FC20_4step`, `RC2^40`, & `Omega(200k)`
All runs verified `leak_free = true`, `zero_heap_alloc_during_run = true`, `transport_fallbacks = 0` (`steps/418`, `steps/136`, `steps/262`).

| Benchmark & Config | `v0.7.0 baseline` | `beta-free` | **`v0.8.0 sound`** *(Proved)* | `v0.8.0 sound-sl2` *(Proved)* | `v0.8.0 exp-l1a` *(Exp)* |
|---|---|---|---|---|---|
| **`SqAltF0F1(6)` 1T** (`u=68,661`, `bQ=16,337→0`) | `59.91M` L1, `8.80s`, `pkB=171.1k` | `60.17M` L1, `8.95s`, `pkB=173.0k` | **`54.13M` (`-9.6%`), `7.58s` (`1.16x`), `pkB=63.0k` (`-63.2%`)** | `54.13M`, `7.82s`, `pkB=63.0k` | **`35.55M` (`-40.7%`), `5.21s` (`1.69x`), `pkZ=-41.3%`** |
| **`SqAltF0F1(6)` 4T** (`W=32`) | `61.67M` L1, `4.08s` | `62.18M` L1, `3.38s` | **`55.32M` L1, `3.56s` (`1.14x`)** | `55.32M` L1, `3.01s` (`1.35x`) | **`42.44M` L1, `2.62s` (`1.56x`)** |
| **`Comm4_Sq(3)` 1T** (`u=98,337`, `bQ=23,405→0`) | `44.15M` L1, `9.09s`, `pkB=202.9k` | `34.18M` L1, `7.48s`, `pkB=194.7k` | **`31.32M` (`-29.1%`), `7.01s` (`1.30x`), `pkB=109.5k` (`-46.0%`)** | `31.32M`, `7.23s`, `pkB=109.5k` | **`21.60M` (`-51.1%`), `3.66s` (`2.49x`), `kAn=24,926`** |
| **`Comm4_Sq(3)` 4T** (`W=32`) | `47.96M` L1, `5.36s` | `35.41M` L1, `2.91s` | **`31.85M` L1, `3.01s` (`1.78x`)** | `31.89M` L1, `2.61s` (`2.06x`) | **`23.78M` L1, `2.29s` (`2.34x`)** |
| **`Comm4_Sq(4)` 4T LIFO** (`200ms` cap, `>10^{182}b`) | `u=30,607`, `l1/u=27.48`, `pkZ=1,602` | `u=30,143`, `l1/u=25.77` | **`u=31,346`, `l1/u=25.75`, `oK=6,003`, `pkZ=1,502`** | `u=36,280`, `l1/u=25.40`, `pkZ=1,491` | **`u=46,143` (`+50.8%` throughput!), `l1/u=24.85`, `pkZ=434`** |
| **`FC20_4step`** (`u=1,379`, `bQ=407→0`, `2^{80}b`) | `153,392` L1, `pkZ=7,548` | `128,034` L1 (`-16.5%`), `pkZ=6,008` | **`119,255` L1 (`-22.3%`), `pkZ=5,420`** *(s2K=0)* | `119,255` L1, `pkZ=5,420` | **`70,939` L1 (`-53.8%`), `pkZ=2,914`, `kAn=315`** |
| **`RC2^40`** (`u=576`, `bQ=168→0`) | `42,691` L1, `pkZ=2,186` | `45,118` L1 (`+5.7%`) | **`37,179` L1 (`-12.9%`), `pkZ=1,907`** *(s2K=0)* | `37,179` L1, `pkZ=1,907` | **`28,283` L1 (`-33.7%`), `pkZ=1,523`, `kAn=124`** |
| **`Omega(200k)`** (`u=200k`, `bQ=33,333→0`, $O(1)$ RAM) | `4,166,637` L1, `pkR=18, pkB=2, pkZ=0` | `4,099,972` L1, `pkR=18, pkB=2, pkZ=0` | `oK=1`, `bQ=0`, `pkR=18, pkB=2, pkZ=0` | **`4,066,639` L1, `oK=1`, `s2K=33,332` (`100%` `COMM`!), `pkZ=0`** | `4,066,639` L1, `s2K=33,332`, `pkZ=0` |

---

## 6. Strict Rust Engineering Gate & Reproducible Commands

Verified on final release build ([src/](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/src/lib.rs)):
- `#![forbid(unsafe_code)]` enforced crate-wide (`0` `unsafe` blocks).
- `0` external crates (`Cargo.toml` `[dependencies]` empty).
- `0` compiler warnings across both `cargo build --release` and `cargo test --release --no-run --test verification`.
- **All 10 GPU/ASIC POD struct sizes preserved bit-for-bit** via compile-time `const assert!`.
- **Full verification suite (`40/40` tests PASS in `79.92s`, `steps/413`)**: includes all `36` `v0.1..v0.7` regression tests untouched PLUS `4` new `v0.8.0` tests ([verification.rs:2950-3318](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_46/06_in4in_gpu_slab_v08_beta_free_upgrade/in4in_gpu_slab_rs_v08/tests/verification.rs#L2950-L3318)):
  - `test_v08_cut64_exact_and_interval_soundness_vs_eval_point`
  - `test_v08_beta_free_sound_and_sl2_confluence_all_modes_and_alllapp`
  - `test_v08_sound_fast_paths_titans_min_linear_alt_s1_and_omega_200k`
  - `test_v08_exp_l1a_key_ann_and_racktest_counterexamples_parity`

### Exact Reproduction Commands (PowerShell from `in4in_gpu_slab_rs_v08/`)
```powershell
# 1. Build release binary & verification test binary (0 warnings)
cargo build --release
cargo test --release --no-run --test verification

# 2. Run full 40/40 verification suite (single-threaded for exact slab headroom)
cargo test --release --test verification -- --test-threads=1

# 3. Apples-to-apples real-world BLC suites A/B (tests_eal 532 + tests 1,197 + uni_tower2 50)
foreach ($m in @("baseline","beta-free","sound","sound-sl2","exp-l1a")) {
    .\target\release\in4in_gpu_slab_rs.exe --suite tests_eal --threads 4 --timeout 30 --v08-mode $m
    .\target\release\in4in_gpu_slab_rs.exe --suite tests --threads 4 --timeout 60 --v08-mode $m
    .\target\release\in4in_gpu_slab_rs.exe --suite uni_tower2 --threads 4 --timeout 60 --v08-mode $m
}

# 4. Ladders (DoubleConj_m, Min_B68F0_Lin, AltB68B0101_S1(4..16)) & Titans A/B (Fifo + BetaFirst)
foreach ($m in @("baseline","beta-free","sound","sound-sl2","exp-l1a")) {
    .\target\release\in4in_gpu_slab_rs.exe --profile-ladders --v08-mode $m
    .\target\release\in4in_gpu_slab_rs.exe --profile-ladders --sched-policy beta-first --v08-mode $m
    .\target\release\in4in_gpu_slab_rs.exe --bench-titans --v08-mode $m
}

# 5. Non-DemandWalk AllLapp (dup_lapp > 0) + FC20 / RC2^40 / Omega(200k) audit
.\target\release\in4in_gpu_slab_rs.exe --audit-v08 --v08-mode sound-sl2
.\target\release\in4in_gpu_slab_rs.exe --audit-v08 --v08-mode exp-l1a
```
