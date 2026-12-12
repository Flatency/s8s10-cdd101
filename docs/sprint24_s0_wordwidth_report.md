# Sprint 24 Track 24B — `S0` Dynamic Strings Without `split` & Strict $w = \Theta(\log |D|)$ Word-Width Barriers

- **Project Codename**: `Candidate 101` / `s8s10-cdd101`
- **Target Open Problem**: Historical Open Problem #2 in Compressed Dynamic Strings — *Exact complexity of deterministic persistent dynamic strings WITHOUT `split` (`S0 = {bit, concat, equal}` and `S1 = S0 + pop_{<=21} + Pow`) under strict RAM word width $w = \Theta(\log |D|)$ where unfolded lengths $N \le 2^{|D|}$ do NOT fit in $O(1)$ machine words.*
- **Epistemic Legend**: `[机证]` Lean 4.24.0 machine-checked (`Init`-only, 0 `sorry`, 0 custom axioms, 0 `native_decide`) · `[已证]` Mathematical proof / verified literature audit · `[实测]` Reproducible Python benchmark (`results.json`) · `[证伪]` Refuted conjecture / broken reduction · `[开放]` Genuine open research problem.

---

## 1. Executive Summary of Results

1. **Literature Audit Verdict (1994–2026) `[已证]`**:
   - **NO 2023–2026 paper** establishes a deterministic $\omega(1)$ lower bound for `split`-free persistent `S0 = {bit, concat, equal}`.
   - **NO 1994–2026 paper** establishes a deterministic $O(\operatorname{polylog} |D|)$ per-operation upper bound under strict word width $w = \Theta(\log |D|)$ when $N \le 2^{|D|}$.
   - **Every** existing dynamic-string structure (Mehlhorn–Sundar–Uhrig 1994/1997, Alstrup–Brodal–Rauhe 2000, Nishimoto et al. MFCS 2016, Gawrychowski et al. SODA 2018, Kempa–Kociumaka STOC 2019–SODA 2026, Kaneda–Arimura–Inenaga `FeAVL` 2026) fails **twice** under $(N \le 2^{|D|}, w = \Theta(\log |D|))$:
     1. Their $O(\operatorname{polylog} N)$ update time degrades to $\Omega(|D|)$ per operation ($\Omega(|D|^2)$ total) when $N = 2^{|D|}$;
     2. They assume $w = \Omega(\log N)$ so unfolded string lengths / run-length exponents / index offsets fit in $O(1)$ machine words.

2. **`split`-Free Collapse of Gawrychowski SODA 2018 §7 `[证伪]` + `[机证]`**:
   - Gawrychowski et al.'s $\Omega(\log N)$ cell-probe lower bound (SODA 2018 §7) **does NOT survive without `split`** `[证伪]`:
     - **Refutation under $w = \Omega(\log N)$**: Under Gawrychowski's own word-width assumption ($w = \Omega(\log N)$), randomized `S0 = {bit, concat, equal}` admits an **$O(1)$ worst-case time per `bit`, `concat`, AND `equal`** algorithm via the monoid homomorphism `(polyHash u, α^|u| mod p, len u)` (`polyHash_concat_hom` `[机证]`), unconditionally refuting ANY $\omega(1)$ randomized cell-probe lower bound for `split`-free `S0` under $w = \Omega(\log N)$ `[已证]`.
     - **Structural Obstruction (`immutable_concat_point_update_depth_barrier`) `[机证]`**: Without `split`, immutable `S0` cannot simulate a single-position update on a length-$2^k$ string in fewer than $k = \log_2 n$ `concat` operations on average (proved via exact Kraft equality `concatTree_kraft_equality` and tight External Path Length bound `concatTree_epl_lower_bound`: `T.epl ≥ k * 2^k`). Thus any $\Omega(\log n)$ dynamic-array chronogram reduction divides by $\Theta(\log n)$ `concat`s per update, collapsing to a trivial $\Omega(1)$ per `S0` op!

3. **Exact Reduction & Strict $w = \Theta(\log |D|)$ Word-Width Barrier `[机证]`**:
   - **Unary `S0` $\equiv$ `Add-SLP-EQ` $\equiv$ DAG `#Paths-EQ`**: `s0_equal_encodes_addslp_equal` `[机证]` proves that `equal(X, Y)` on unary `S0 = {bit(0), concat, equal}` is 100% equivalent to integer equality of Addition-Only Straight-Line Programs (`Add-SLP`), and `s0_equal_implies_addslp_len_eq` `[机证]` proves `Add-SLP` length equality is a strictly necessary precondition for general binary `S0`.
   - **Generalizing `StrictLCOIN_HeaderCapable` to Dynamic Strings**: `addslp_exp_bitwidth` and `addslp_realizes_all_exp_values` `[机证]` show `Add-SLP`s of size $\le 2g + 1$ realize ALL $2^g$ integers $\{1, \dots, 2^g\}$. Combined with `pigeonhole_fin` and `pow2_eventually_beats_poly`, `compositional_summary_word_barrier` and `explicit_len_impossible_in_logD_word_width` `[机证]` prove that **NO $O(1)$-word explicit length header and NO node-local compositional summary in strict $w = \Theta(\log |D|)$ Word-RAM can be sound** (forcing $\Omega(g / \log g)$ words per node for any node-local representation).

4. **Algorithmic Spectrum for Deterministic `Add-SLP-EQ` Under $w = \Theta(\log g)$ `[已证]` + `[实测]` + `[机证]`**:
   - **Limb-by-Limb Carry-Streaming DP (Dixon $2^{w-2}$-adic lifting)**: $O(g \cdot h / \log g) \le O(g^2 / \log g)$ deterministic word ops in **linear $O(g)$ space** (8.77× less memory than naive big-int DP at $g = 1532$, early-exit on LSB mismatch, soundness certified by `eq_of_limbs_eq_lt_pow` `[机证]`).
   - **Subquadratic Breakthrough for Bounded Frontier-Width $K$**: Binary-splitting matrix products + FFT solve disjoint deep `Add-SLP`s (e.g., Binary vs. Zeckendorf representations of the same random $n$-bit integer $N$, sharing ZERO internal nodes!) in **$O(K^\omega \cdot g \log g)$ word ops** — **5.28× faster** than Limb-DP at 1024 bits ($g = 3418$) `[实测]`.
   - **Bit-Width-Independent Symbolic Bypass (`LenCertDAG`)**: `checkLenCert_sound` & `checkLenCert_cost_linear` `[机证]` verify algebraic length identities (commutativity, associativity, doubling `2a=a+a`, power-of-2 shifts, scaling/cancellation) in **$O(|C|)$ steps independent of $2^g$ bit-width** (`doubling_distributive_cert_O1` `[机证]` verifies an exponential-value identity in 8 steps for ALL $g : \mathbb{N}$; **4,553.6× faster** than Limb-DP at depth 1024 `[实测]`).

5. **Randomized Separation Between Unary `S0` and Binary `S0` Under $w = \Theta(\log |D|)$ `[机证]` + `[实测]`**:
   - On **Unary `S0` (`Add-SLP`)**, single-word random prime hashing `val(u) mod p` ($p < g^c$) achieves **$O(1)$ time and $O(1)$ words per op** with collision probability $\le g / \pi(g^c) = O(\log g / g^{c-1}) \to 0$ (1.25% worst-case at $g = 1024, c = 2$).
   - On **Binary `S0`**, constructing $L = \prod_{q \le B} q^{\lfloor \log_q(g^c) \rfloor} < 2^g$ yields a size-$\le 2g+3$ pair $(1 \cdot 0^L, 0^L \cdot 1)$ where **every** prime $p \le g^c$ with $B$-smooth $(p - 1)$ suffers **100% polynomial-hash collision for EVERY base $\alpha \in \mathbb{F}_p^\times$** (`fermat_smooth_lcm_collision` `[机证]`): empirically **100.0%** of all odd primes for $c = 1.0$, **67.5%** for $c = 1.5$, and **27.1%** (22,250 / 82,024 primes, climbing toward Dickman $\rho(2) \approx 30.7\%$) for $c = 2.0$ at $g = 1024$ `[实测]`.

---

## 2. Task 1: Detailed Literature Audit (1994–2026) `[已证]`

| Paper / Year | Deterministic? | Operations | Reported Time Bounds | Word Width Assumed | Behavior at $N = 2^{|D|}, w = \Theta(\log |D|)$ |
|---|---|---|---|---|---|
| **Mehlhorn–Sundar–Uhrig** (SODA 1994 / Algorithmica 1997) | Yes (also rand.) | `make`, `concat`, `split`, `equal` | Det: $O(\log N(\log m \log^* m + \log N))$ upd, $O(1)$ `equal` | $w = \Omega(\log N)$ (RLE block lengths + signature IDs) | Degrades to $\Omega(|D|^2)$ per op ($\Omega(|D|^3)$ total) & violates $w = \Theta(\log |D|)$ |
| **Alstrup–Brodal–Rauhe** (SODA 2000) | Rand. / Det. variants | `concat`, `split`, `equal`, pattern match | $O(\operatorname{polylog} N)$ updates | $w = \Omega(\log N)$ | Degrades to $\Omega(\operatorname{poly}(|D|))$ per op & violates $w = \Theta(\log |D|)$ |
| **Nishimoto et al.** (MFCS 2016) | **Yes** | Insert/delete (`split`/`concat`), LCE | $O(\operatorname{polylog} N)$ in $O(z \log N \log^* M)$ space | **Explicitly** assumes $M \ge 4N$ in $O(1)$ words ($w = \Omega(\log N)$) | Violates $w = \Theta(\log |D|)$; space & time blow up by $\log N = \Theta(|D|)$ |
| **Gawrychowski et al.** (SODA 2018, *Optimal Dynamic Strings*) | No (w.h.p.) | `make`, `concat`, `split`, `equal`, `LCP`, `compare` | $O(\log N)$ w.h.p. upd, $O(1)$ query; **§7 LB**: $\Omega(\log N)$ amort. | $w = \Omega(\log N)$ | Upper bound is $\Theta(|D|)$/op; **§7 LB requires `split` (refuted on `S0`!)** |
| **Kempa–Kociumaka** (STOC 2019, 2022; FOCS 2023; SODA 2026) | Yes (DSA) / Cell-probe LBs | Dynamic SA / Static SA, LCP, LCE, BWT, LF, $\Phi$ | DSA: $O(\log^{3+o(1)} N)$; SODA 2026 LBs: $\Omega(\log N / \log\log N)$ & $\Omega(\log\log N)$ | $w = \Theta(\log N)$ | Targets static compressed indexing / mutable text, not split-free `S0` under $w = \Theta(\log |D|)$ |
| **Kaneda–Arimura–Inenaga** (arXiv:2607.01580, 2026, `FeAVL`) | No (Karp–Rabin w.h.p.) | Fully persistent `split`, `concat`, char upd, `equal`, LCE | $O(\log N)$ worst-case upd, $O(\log N)$ w.h.p. `equal` | $w = \Omega(\log N)$ | Randomized; $O(\log N) = \Theta(|D|)$/op at $N = 2^{|D|}$ & Karp–Rabin mod $p \le \operatorname{poly}(|D|)$ fails |

### Exact Pinpoint of Where `split` and $w = \Omega(\log N)$ Are Required
1. **Why `split` is indispensable in Gawrychowski SODA 2018 §7**:
   - The §7 lower bound reduces from dynamic partial-sums / prefix-equality (Fredman–Saks 1989 / Pătrașcu–Demaine 2004).
   - Simulating a point update `A[j] := x` on a length-$n$ string $S$ requires `split(S, j-1)`, `split(R, 1)`, and two `concat`s.
   - Simulating a prefix query `prefix(S, i)` requires `split(S, i)`.
   - Without `split`, immutable `S0` cannot mutate past handles or slice prefixes in $O(1)$ operations; recreating a single leaf at depth $d$ requires $d$ `concat` operations, averaging $\ge \log_2 n$ `concat`s per update (`immutable_concat_point_update_depth_barrier` `[机证]`).
2. **Why $w = \Omega(\log N)$ is indispensable in all upper bounds**:
   - Every locally consistent parsing / recompression / AVL-grammar structure stores subtree lengths or RLE exponents up to $N$. When $N = 2^{|D|}$, storing even ONE unfolded length requires $\Theta(|D| / \log |D|)$ words of width $w = \Theta(\log |D|)$ (`explicit_len_impossible_in_logD_word_width` `[机证]`).
   - Even randomized Karp–Rabin polynomial hashing requires prime $p > 2 \cdot N = 2^{|D|+1}$ (which is $\Omega(|D|)$ bits, NOT $O(\log |D|)$ bits!) to keep Schwartz–Zippel degree-collision error $\le N/p$ small.

---

## 3. Task 2: `Add-SLP` Equality Complexity & Empirical Benchmarks `[已证]` + `[实测]`

### 3.1 Algorithmic Spectrum Under Strict $w = \Theta(\log g)$ Word Width

| Deterministic / Randomized Algorithm | Mode | Time (Word Ops, $w = \Theta(\log g)$) | Working Space (Words) | Status |
|---|---|---|---|---|
| Naive Big-Int DP | Dynamic / Static | $O(g \cdot h / \log g) \le O(g^2 / \log g)$ | $O(g \cdot h / \log g) \le O(g^2 / \log g)$ | `[已证]` `[实测]` |
| **Limb-by-Limb Carry-Streaming DP** (base $2^{w-2}$, Dixon lifting) | Static `equal(u,v)` | $O(g \cdot h / \log g) \le O(g^2 / \log g)$ | **$O(g)$** ($2g$ words; early-exit!) | `[机证]` `[实测]` |
| Deterministic CRT Streaming (first $\lceil h/\log h\rceil$ primes) | Static `equal(u,v)` | $O(g \cdot h / \log h) \le O(g^2 / \log g)$ | **$O(g)$** ($g$ words; early-exit!) | `[已证]` `[实测]` |
| Redundant Signed-Digit (Avizienis) DP | Dynamic / Static | $O(g \cdot h / \log g)$ (only reduces parallel depth to NC¹, NOT sequential RAM ops!) | $O(g \cdot h / \log g)$ | `[已证]` |
| **Binary-Splitting Matrix Product + FFT** (frontier width $K$) | Static `equal(u,v)` | **$O(K^\omega \cdot g \log g)$** (beats $O(g^2/\log g)$ whenever $K = o((g/\log^2 g)^{1/\omega})$!) | $O(K^2 \cdot g / \log g)$ | `[已证]` `[实测]` |
| **Symbolic Difference-DAG / `LenCertDAG`** | Certified / Algebraic | **$O(\|C\|)$** (completely independent of $2^g$ bit-width!) | $O(\|C\|)$ | `[机证]` `[实测]` |
| Randomized Single-Word Prime Hash (`val mod p`, $p \le g^c$) | Dynamic **Unary `S0`** | **$O(1)$ per op / $O(g)$ total** | **$O(g)$** (1 word/node) | `[已证]` `[实测]` |

### 3.2 Reproducible Benchmark Results (`audit_addslp_and_s0.py` → `results.json`) `[实测]`

#### Family A — Deep Doubling + MSB-Only Difference (Forces Full Limb Rounds)
| $g$ | $w$ | Naive Big-Int Ops (Peak Words) | Limb-Streaming Ops (Peak Words) | Space Savings | CRT Streaming Ops | Sparse-Adjoint Ops |
|---:|---:|---:|---:|---:|---:|---:|
| 188 | 16 | 669 (664) | 1,128 (376) | **1.77×** | 4,888 | 250 |
| 380 | 18 | 2,159 (2,151) | 3,420 (760) | **2.83×** | 16,720 | 506 |
| 764 | 20 | 7,709 (7,694) | 12,224 (1,528) | **5.04×** | 58,064 | 1,018 |
| 1,532 | 22 | 26,883 (26,857) | 41,364 (3,064) | **8.77×** | 202,224 | 2,042 |

#### Family B — Disjoint Binary vs. Zeckendorf (Fibonacci) Chains for Same Random $n$-Bit Integer $N$
*(Zero shared internal nodes $\implies$ Sparse-Adjoint blows up to $n-1$ coefficient bits; bounded frontier width $K \le 3 \implies$ Binary-Splitting achieves strictly subquadratic $O(g \log g)$ word ops!)*

| $n$ bits | DAG Size $g$ | Limb-Streaming Ops | Binary-Splitting Ops | Speedup (Limb / BinSplit) | Sparse-Adjoint Max Coeff Bits |
|---:|---:|---:|---:|---:|---:|
| 64 | 218 | 1,308 | 1,312 | 1.00× | 63 |
| 128 | 415 | 3,735 | 2,916 | **1.28×** | 127 |
| 256 | 859 | 13,744 | 6,520 | **2.11×** | 255 |
| 512 | 1,695 | 45,765 | 14,251 | **3.21×** | 511 |
| 1,024 | 3,418 | 164,064 | 31,054 | **5.28×** | 1,023 |

#### Family D — Algebraic Deep Identity `((X+Y)+(X+Y)) == ((X+X)+(Y+Y))` at Value $\sim 2^{\text{depth}}$
- Across `depth = 64, 256, 1024, 4096`, Sparse-Adjoint / `LenCertDAG` requires **exactly 12 word ops** with **max 2 coefficient bits**, achieving a **4,553.6× speedup** over Limb-Streaming DP at `depth = 1024` (and remaining $O(1)$ even at $2^{4096}$).

#### Smooth-LCM Fermat Attack — Binary `S0` vs. Unary `S0` Under Strict $w = c \log_2 g$ (`P_max = g^c`)
| $g$ | $c$ | $P_{\max} = g^c$ | Smooth Bound $B$ | $L$ Bits | Binary `S0` 100%-Colliding Primes | Unary `S0` Worst-Case Bound |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 2.0 | 4,096 | 11 | 57 | 109 / 563 (**19.4%**) | 11.37% |
| 128 | 2.0 | 16,384 | 29 | 126 | 450 / 1,899 (**23.7%**) | 6.74% |
| 256 | 2.0 | 65,536 | 67 | 252 | 1,695 / 6,541 (**25.9%**) | 3.91% |
| 512 | 2.0 | 262,144 | 139 | 507 | 6,102 / 22,999 (**26.5%**) | 2.23% |
| 1,024 | 2.0 | 1,048,576 | 293 | 1,018 | 22,250 / 82,024 (**27.1%**) | **1.25%** |
| 1,024 | 1.5 | 32,768 | 503 | 1,015 | 2,368 / 3,511 (**67.5%**) | 29.17% |
| 1,024 | 1.0 | 1,024 | 691 | 1,021 | 171 / 171 (**100.0%**) | 100.00% |

---

## 4. Task 3: Standalone Lean 4.24.0 Mechanization (`S0WordWidthAndLengthBarrier.lean`) `[机证]`

- **Compiler**: `C:\Users\ASUS\.elan\toolchains\leanprover--lean4---v4.24.0\bin\lean.exe`
- **Compilation Verdict**: Exit code `0`, `0` errors, `0` warnings, `0` stdout, `0` `sorry`, `0` custom axioms, `0` `native_decide`, standalone `Init`-only.
- **Namespace**: `S8S10.S0WordWidthAndLengthBarrier`
- **Theorem Inventory**: **44 public theorems** (all 44 audited in `AxiomAudit.lean` → `axiom_audit_output.txt`, depending solely on Lean 4's standard axioms `propext`, `Quot.sound`, and `Classical.choice`).

| Part | Key Mechanized Theorems | Mathematical Meaning |
|---|---|---|
| **Part 1** (18 thms) | `doublingDAG_wf`, `addslp_exp_bitwidth`, `evalNode_le_pow2`, `addslp_realizes_all_exp_values`, `pigeonhole_fin`, `pow2_eventually_beats_poly`, `compositional_summary_word_barrier`, `explicit_len_impossible_in_logD_word_width` | `Add-SLP`s of size $\le 2g+1$ realize all $2^g$ integers; NO $O(1)$-word explicit-length header or node-local summary exists under strict $w = \Theta(\log |D|)$! |
| **Part 2** (7 thms) | `evalBits_toUnaryS0`, `s0_equal_encodes_addslp_equal`, `s0_evalBits_length_eq_addslp`, `s0_equal_implies_addslp_len_eq`, `s0_binary_exp_length` | Unary `S0` `equal` $\iff$ `Add-SLP` equality; binary `S0` `equal` $\implies$ `Add-SLP` length equality. |
| **Part 3** (10 thms) | `divLinComb_sound`, `isDoublingChain_sound`, `applyCertStep_sound`, `checkLenCert_sound`, `checkLenCert_cost_linear`, `doubling_distributive_cert_O1` | Verified `LenCertDAG` checker runs in $\le \|C\|$ symbolic steps, independent of $2^g$ unfolded bit-width; fixed 8-step witness certifies exponential identities for all $g$. |
| **Part 4** (1 thm) | `eq_of_limbs_eq_lt_pow` | Certifies completeness/soundness of $O(g)$-space Limb-by-Limb Carry-Streaming DP (`2^w`-adic lifting). |
| **Part 5** (8 thms) | `concatTree_kraft_equality`, `concatTree_leaves_le_pow2_height`, `concatTree_epl_lower_bound`, `immutable_concat_point_update_depth_barrier`, `polyHash_concat_hom`, `fermat_smooth_lcm_collision` | Refutes `split`-free chronogram lower bounds (`epl ≥ k·2^k` + `O(1)` homomorphic hash under $w = \Omega(\log N)$) and formalizes the Fermat smooth-LCM attack on binary `S0` under $w = \Theta(\log |D|)$. |

---

## 5. Remaining Open Frontier `[开放]`

1. **General Static Subquadratic Deterministic `Add-SLP-EQ` (`#Paths-EQ`) `[开放]`**: Does there exist a deterministic $O(g^{2-\varepsilon})$-word-op algorithm for `Add-SLP-EQ` on **unbounded frontier-width** ($K = \Theta(g)$, depth $h = \Theta(g)$) DAGs in strict $w = \Theta(\log g)$ Word-RAM, or is $\Theta(g^2 / \log g)$ optimal?
2. **Deterministic $\omega(1)$ Cell-Probe Lower Bound for `split`-Free `S0` Under $w = \Theta(\log |D|)$ `[开放]`**: Because randomized unary `S0` (`Add-SLP-EQ`) IS $O(1)$ per op under $w = \Theta(\log g)$, any unconditional $\omega(1)$ lower bound for unary `S0` must strictly separate **deterministic** from **randomized** Word-RAM. For **binary `S0`** under $w = \Theta(\log |D|)$, even whether $O(1)$ worst-case randomized time (using non-polynomial or $O(1)$-word non-commutative hashing) is achievable remains open.
3. **Extension to `S1 = S0 + pop_{<=21} + Pow` `[已证]` / `[开放]`**: Adding `Pow` (`X^k`) and bounded-depth `pop_{<=21}` (as in S8S10 / `PolySat`) strictly subsumes `S0` (so all `Add-SLP` word-width barriers apply identically), while `LenCertDAG`'s `pow2ShiftL` / `unfoldDoubleL` / `cancelScale` rules show how `PolySat`-style symbolic certificates bypass the $2^{|D|}$ bit-width barrier on all algebraically derivable equalities without ever materializing explicit lengths.

---

## 6. Artifact Index

- [S0WordWidthAndLengthBarrier.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_24/02_s0_dynamic_strings_bounds/S0WordWidthAndLengthBarrier.lean)
- [AxiomAudit.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_24/02_s0_dynamic_strings_bounds/AxiomAudit.lean)
- [axiom_audit_output.txt](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_24/02_s0_dynamic_strings_bounds/axiom_audit_output.txt)
- [audit_addslp_and_s0.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_24/02_s0_dynamic_strings_bounds/audit_addslp_and_s0.py)
- [results.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_24/02_s0_dynamic_strings_bounds/results.json)
- [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_24/02_s0_dynamic_strings_bounds/report.md)
