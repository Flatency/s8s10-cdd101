# Wave 2 破局研究总报告：P3b 无坐标物化、度-3 拓扑因果税、Davenport–Schinzel / Tarjan 界与 EAL vs UTLC 边界

> **协同波次定位与严格证据纪律**：本报告汇总主会话 Sprint 19 Wave 2 并行派生的三路纯理论与机械化验证攻坚成果，严格区分：
> - `[机证]`：Lean 4.24.0 零代码 `sorry`、零自定义公理机器证明并经 `#print axioms` 全量审计；
> - `[已证]`：由定义、群论与组合不变量严格推导确立的数学定理或精确障碍；
> - `[实测]`：经可复现脚本在真实 `LS10` / `Proto 6.1` / `TarjanLS10Net` / `P3b-Det` / `P3b-KR` 引擎下精确跑通并实现 `0` 错配校验的数据；
> - `[证伪]`：被明确反例或测量结果无条件否定的猜想/加速路线；
> - `[开放]`：尚待解决的精确理论边界。

---

## 执行摘要：四大核心问题裁决矩阵

| 攻关方向 | 精确裁决 | 证据标签 | 核心产物与代表量化证据 |
|---|---|---|---|
| **1. P3b 闭环稳定子群化简与保序 `Pow(R,e)` 轨道跳转** | 精确建立任意碰撞 $\iff W_{\mathrm{loop}} \in \mathrm{Stab}_{F^+}(0, \varepsilon)$ 机证等价与 $O(\|P\|)$ 构造；以保序无挠动力学在 $<1\text{ ms}$ 内跳过 $e=2^{60}$ 次幂（含非二进吸引子 $x^*=1/3$）；**彻底击碎 Mechanism A**（`RC2^40` `12.88x` 压入线性 SLP 步、`MultiQuery(24)` `5.59x`、`btree(24)` $O(u\log u)$），但 **Mechanism B（`SqAltF0F1`/`Comm4_Sq`）构成真正 P3b 非塌缩硬壁垒**（`62.28B`/`2.645T` 非游程翻转击穿 `Pow`/RLE/DPDA PL 表，区分随机 `P3b-KR` `45.60x–51.58x` vs 零错确定性 `P3b-Det` $\approx O(u^{1.77})$） | `[机证]`+`[已证]`+`[实测]`+`[证伪]` | `REPORT_WAVE2_P3B.md`<br>`verify_p3b_breakthrough.py`<br>`results_wave2_p3b.json`<br>`Wave2BreakthroughSpec.lean` |
| **2. 度-3 拓扑预付费 $\to$ 因果拷贝税与 `cBr = O(1)`** | 严格证明 **`allAPP` 放置下 `dc == 0 => has_sub_unit_dup == False`**（对比 `allLAPP` 在 `dc=0` 通过 `dup_lapp` 诞生 `sub=1`）；但同时发现 `SYN9_pre1_APP`（$u=38, dc=0$）构成的深度 12 $F_{(0,1)}^{\mathrm{cpt}}$ 导线其完整 8-bit 域已达 `cBr=2, F2=3, Kc=9`（且 BFLW 在 $O(n)$ `Cat` 共享下 `dc=0` 即达 `cBr=n+1`），故**度-3 有界性自身不单独封死 `Cat` 扇出**，全 UTLC `cBr <= 2` 仍精确归结于两条开放对抗路线 | `[已证]`+`[实测]`+`[开放]` | `REPORT_WAVE2_DS.md`<br>`verify_ds_tarjan_tax.py`<br>`results_wave2_ds.json` |
| **3. Davenport–Schinzel $DS(m, s\le 3)$ + Tarjan 路径压缩** | 明确区分**时间查询到达序**（非 $DS(u, O(1))$，`Proto52` `t_leaf_s=647` `[证伪]`）与**空间包络序**（全 UTLC 实测均满足 `l2r_reg_s <= 2`、`l2r_line_s <= 1` 与 `s_bin_path <= F2_bound <= 3` 即 `ABABA`-free；对比 `BFLW(2..5)` 单次冷查询即 `l2r_line_s = 6 -> 15 -> 31 -> 63` `[实测]`）；结合条件 **`(C1)+(C2)+(C3a/b)`**，`TarjanLS10Net` 在 `unsafe_LS_btree_v1(k=8..40)` 上将 `ram/u` 压平为 **`45.72 → 47.97`**（$15.6\times$ 规模仅 `+2.25/u`），在共享 `Cat` 脊柱（`D=512`）实现 **`354.7x`** 压缩提速 | `[已证]`+`[实测]`+`[证伪]` | `REPORT_WAVE2_DS.md`<br>`Wave2BreakthroughSpec.lean`（`invAck` 与 `ds3Cost` 桥梁） |
| **4. 根本设想检验：在 $O(\log(n+u))$ Word-RAM 下 EAL 与完整 UTLC 之间是否存在本质复杂度鸿沟？** | **三层精确回答**：<br>① **Layer 1（`P3a` Bit-SLP ADT）**：**存在实质多项式鸿沟 `[证伪]`**（EAL $O(n+u)$ vs 非 RLE `RC2^k` $\Omega(u^2)$ & 抗 RLE `Comm4_Sq` $\Omega(u^{1.58})$）；<br>② **Layer 2a（通用 `P3b` 线性表示/黑盒指纹）**：**Mal'cev 定理 + $[F,F]$ 无穷单性**证明任意域上有限维线性表示 $\rho: F \to GL_d(K)$ 必杀死 $[F,F]$，且一般 `F-SLP` `Stab_F` 是 $\mathsf{PSPACE}$-完全的（禁止通用 `P`/`BPP` 捷径 `[已证]+[机证]`）；<br>③ **Layer 2b（$\lambda$-可达切片）**：典型/循环/Mechanism A 塌缩至 $O(n+u)$–$O(u\alpha(u))$（`[机证]+[实测]`），而能否以 $O((n+u)\alpha(n+u))$ 或 $O(u\,\mathrm{polylog}\,u)$ **确定性**闭合交替双生成元平方（`SqAltF0F1`/`Comm4_Sq`）仍 **`[开放]`** | `[机证]`+`[已证]`+`[证伪]`+`[开放]` | `REPORT_WAVE2_LEAN.md`<br>`Wave2BreakthroughSpec.lean`（**`1,343` 行、`88` 公开 / `94` 总定理、`0` 代码 `sorry`、`88/88` 公理审计通过**） |

> **Lean 4.24.0 全研究库累计规模（本会话实测编译通过 `exit = 0`）**：  
> 涵盖 `BKAlgebraBounds.lean`（`826` 行，`36` 公开 / `46` 总定理）、`Track1InfoBounds.lean`（`552` 行，`13` 公开 / `20` 总定理）、`BKModelHierarchySpec.lean`（`899` 行，`60` 公开 / `66` 总定理）、`Addendum2Synthesis.lean`（`175` 行，`3` 公开 / `7` 总定理）与新增 `Wave2BreakthroughSpec.lean`（`1,343` 行，`88` 公开 / `94` 总定理），研究区共 **5 份 Lean 4.24.0 模块、`3,795` 行、`200` 条公开定理（`233` 条总定理/引理）、`0` 代码 `sorry`、`0` 自定义公理**。

---

## 第一部分：P3b 无坐标物化理论 —— 稳定子群归约、保序轨道跳转与 A/B 机制大分化（Track A + Track C）

### 1.1 精确闭环稳定子群等价定理 `[机证]` + `[已证]` + `[实测]`

在 `LS10` 与 `LambdascopeFPlusSoundness.lean` 的左向右图表复合约定（`cat(A, B)(x) = B(A(x))`, `evalWord4 (w1 ++ w2) x = evalWord4 w2 (evalWord4 w1 x)`）下，Track C 在 `Wave2BreakthroughSpec.lean` 中机证、Track A 在 `verify_p3b_breakthrough.py` 中实测验证了以下严格同构：

1. **线性点实现器与压缩 `LSRope` DAG（`[机证]` + `[实测]`）**：  
   定义显式 4-生成元点实现函数 `pointGenWord : CanonPoint → List Gen4`，满足 `pointGenWord_length_le`（$(p.\mathrm{slot} + 2|p.\mathrm{stk}| + 2)$ 上界，Python 版最紧界 $\le s + 2|\mathrm{stk}| + 1$）与 **`evalWord4_pointGenWord`**（`∀ p, evalWord4 (pointGenWord p) CanonPoint.zero = p` `[机证]`；实测 `0/300` 错配，最大长度比 `1.7308`）；在压缩 `BitNode` 层面上 $E(u \cdot v) = \mathrm{cat}(E(u), \mathrm{lift}(E(v), \mathrm{ones}(u)))$ 保持 $O(|\mathrm{BitNode}(\mathrm{stk})| + 1)$ DAG 规模（`0/300` 错配，最大节点比 `2.5`）。
2. **在飞碰撞 $\leftrightarrow$ $\mathrm{Stab}_F(0, \varepsilon)$ 机械化等价（`[机证]` + `[已证]` + `[实测]`）**：  
   Lean 4 机证定理 **`loop_stabilizer_iff_eval_eq`**（连同 `loop_stabilizer_iff_stabilizes`、`stabilizer_conj_iff`、`loop_stabilizer_zero_dpda`）：
   $$\mathrm{evalLSRope}\; r\; p = q \;\Longleftrightarrow\; \mathrm{evalWord4}\big(\mathrm{pointGenWord}\; p \mathbin{+\!+} \mathrm{compileLSRope}\; r \mathbin{+\!+} \mathrm{invWord4}(\mathrm{pointGenWord}\; q),\; \mathrm{CanonPoint.zero}\big) = \mathrm{CanonPoint.zero}.$$
   Track A 在全网演化上实现每步 $O(1)$ 节点的动态 $R_P$ 闭包，验证全部 `9` 组实际交互网中 `rp_err = 0`, `wloop_err = 0`, `beta_err = 0`（且绝大多数实际 `dup_ann` 落入非阿贝尔化核外非平凡稳定子 $\Phi(W_{\mathrm{loop}}) \neq (0,0)$），并证明 `beta` 分支条件 `iv0[0] == 0` 严格等价于 Thompson 保序关系 $w_{ab}(0,\varepsilon) \le (0,\varepsilon)$（$\psi(w_{ab}(0,\varepsilon)) \le 1$）。
3. **BFLW 反对无求值通用 `F-SLP` 指纹与线性表示的不可越红线（`[已证]` + `[机证]`）**：  
   - **障碍 A（$\mathsf{PSPACE}$-完全）**：Track A 验证 $R_{9/16} := \mathrm{cat}(x_0, \mathrm{cat}(x_1^{-3}, x_0^{-1}))$ 将 $(0,\varepsilon) \mapsto (0, \text{"1000"}) \equiv 9/16$，因此任意 $F$-SLP $G_\Phi$ 的固定点求值直接归约至闭环稳定子判定 $W_\Phi := \mathrm{cat}(R_{9/16}, \mathrm{cat}(G_\Phi, \mathrm{rev}(R_{9/16}))) \in \mathrm{Stab}_F(0, \varepsilon)$ —— 它在 $\mathsf{PSPACE} \not\subseteq \mathsf{BPP}$ 下同时否定一切针对**未求值**黑盒 $F$-SLP 的确定性（`P`）或随机（`BPP`）多项式时间代数恒等式检验。
   - **障碍 B（Mal'cev 定理 + $[F,F]$ 单性 `[已证]`）**：Track C 严格证明：因为 $F$ 有限生成且任何域 $K$ 上的有限维有限生成线性群都**剩余有限**（Mal'cev 1940），而无限单群 $[F,F]$ 绝不剩余有限，故任何线性表示 $\rho : F \to GL_d(K)$ 必有 $[F,F] \subseteq \ker(\rho)$，只能看见阿贝尔商 $\mathbb{Z}^2$！

### 1.2 保序单调动力学与 `Pow(R, e)` 无挠轨道压缩 `[机证]` + `[已证]` + `[实测]`

由于 Thompson 群 $F$ 保严格线性序 `cpLt`（`evalStepFwd_strict_mono`、`evalLSRope_strict_mono` `[机证]`）且为双射（`evalLSRope_bijective` `[机证]`），`Wave2BreakthroughSpec.lean` 机证**无挠轨道塌缩定理**：
- **`ropePow_no_nontrivial_cycle`**：对任意 $e > 0$，$\mathrm{eval}(r^e, p) = p \iff \mathrm{eval}(r, p) = p$（`CanonPoint` 上绝无非平凡有限周期！），且 **`ropePow_fixpoint_collapse`**、**`ropePow_conj_exact`**、**`ropePow_bshift_fast_jump`** 使得单调不动点及共轭/纯移位幂次与指数 $e = 2^k$ 无关地塌缩为常数步或 $O(\log e)$ 步跳转。
- Track A 构造的 `eval_pow_orbit` 仅按 $\mathrm{Fix}(R)$ 与分段仿射区间的出口/排斥/吸引不动点分界，在 **`< 1 ms`** 内对 `e = 2^{60}` 完成 `6` 类极端测试（$0/21$ 错配 on $e=0..20$），甚至针对**非二进吸引不动点 $x^* = 1/3$**（生成无法被静态 RLE 压缩的无限循环串 `(01)^{2^{60}} 0`）也能在 **`0.811 ms` / `1` 次跳转**中塌缩为闭合 `PowSLP` 符号表达。

### 1.3 五大 Pure-UTLC 杀手的精确两分：**Mechanism A 击穿 vs Mechanism B 硬壁垒** `[实测]` + `[证伪]` + `[已证]`

用 `P3b-Det`（`FlatRLE<=64 + HashCons Raw Cat-SLP + RLE-LCP + Cached Offline O(|G|\log N) Det Jeż`）与 `P3b-KR`（求值后加 128-bit Monte Carlo Karp-Rabin `SLP-EQ`，错率 $< 10^{-25}$）对全部 21 个基准进行零错配（`mismatch == 0`）对测，得出最关键的破局边界：

| 机制分类 | 代表基准（`u`, `max_bit_len`, `max_runs`） | `LS10` ops | **`P3b-Det` ops (`jez`)** | **`P3b-KR` ops** | 精确渐近定性与机理 |
|---|---|---:|---:|---:|---|
| **Mechanism A**<br>（低游程/幂次膨胀） | `RC2^40_NOT_C2g`（`576`, `3.298e12`, **`5`**） | `181,007` | **`14,052`** (`0`) (**`12.88x`**) | `14,052` | 游程恒为 `5`、`max_depth=1`，彻底绕开 AVL 与 Jeż，SLP 步降为 **严格 $O(u)$**（$O(\log u)$-字 RAM 下为 $O(u^2/\log u)$ vs `LS10` $O(u^3/\log u)$） |
| **Mechanism A** | `MultiQuery(24)`（`2,633`, `5.03e7`, **`48`**） | `244,669` | **`43,806`** (`0`) (**`5.59x`**) | `43,806` | `jez = 0`，压入 $O(u \log u)$（由平 RLE / RLE-AVL 消除 $\Theta(u^2)$） |
| **Mechanism A** | `unsafe_LS_btree(24)`（`2,997`, `5,250`, **`90`**） | `159,515` | **`63,432`** (`0`) (**`2.51x`**) | `63,432` | `jez = 0`，压入 $O(u \log u)$ |
| **Mechanism B**<br>（非对易 `F0/F1` 平衡平方树） | `SqAltF0F1(4)`（`4,889`, `3.098e11`, **`62.28B`**） | `27,671,861` | **`5,618,793`** (`5,012,014`) (**`4.92x`**) | **`606,779`** (**`45.60x`**) | **`[证伪]`**：`Pow(R,e)`、RLE、DPDA PL 表（`>400` 断点溢出）全失效；但求值端仅读 $\le 19$ bit 故 `non_jez` $= O(u \log^2 u)$；`P3b-KR` 达 **$O(u\log^2 u)$**（误差 $<10^{-25}$），而**零错误 `P3b-Det`** 仍被离线 `det_slp_eq_jez` 拖在 **`~O(u^{1.77})`** |
| **Mechanism B** | `Comm4_Sq(2)`（`6,735`, `13.07T`, **`2.645T` (`20.2%`)**） | `54,028,006` | **`11,653,470`** (`10,605,950`) (**`4.64x`**) | **`1,047,520`** (**`51.58x`**) | 同上：`P3b-KR` 通过先求值再指纹避开未求值 `BFLW PSPACE` 障碍，实现 `51.58x`；**确定性**亚平方消除 Mechanism B 仍 **`[开放]`** |

---

## 第二部分：度-3 拓扑预付费 $\to$ 因果拷贝税、`DS(m, s≤3)` 与 Tarjan 路径压缩（Track B + Track C）

### 2.1 度-3 局部收缩反向视角：`dc == 0` 子单位边界定理与 `cBr <= 2` 真实缺口 `[已证]` + `[实测]` + `[开放]`

1. **`allAPP` 放置 `dc == 0 => has_sub_unit_dup == False`（`[已证]` + `[实测]`）**：  
   Track B 严格证明：在 `allAPP`（`PH` 与 `HYB`）及 `dc == 0` 下，所有可到达 `LSSafeRope` 边均由保持 `[1, ∞)` 单调性的因子组成（当 `iv0[0] == 0` 时 `rev(w_ab)` 映射 `(1,∞) → (1,∞)`；当 `iv0[0] >= 1` 时 `beta` 包装 `lift(w_ab, 1)`），因此任何 `dup_app` 必返回 `ja[0] >= 1`，无法产生 `sub_unit_dup`。实测中 `T8, G3_chain_M, M_10, SYN9_pre1_APP` 全满足 `sub = 0`；反之 **`allLAPP`** 下 `dup_lapp` 在 `dc = 0` 即直接生出 `sub = 1`（`LAPP_G3_nest`: `u=107, dc=0, sub=1` `[实测]`）。
2. **`SYN9_pre1_APP` 对“仅凭度-3 图直径封死 `cBr`”的诚实限制（`[实测]` + `[开放]`）**：  
   虽然 `SYN9_pre1_APP`（$u=38, dc=0$）在其自身 38 步归约内仅触发 `cBr = 0, Kc = 1`，但其生成的深度 12 $F_{(0,1)}^{\mathrm{cpt}}$ 边（`lo=0, ts=1`）在全 8-bit 域上实测已达 **`cold_B_rank = 2, F2_bound = 3, K_cold = 9`**（且 `BFLW_QBF(n)` 亦在 `dc = 0` 通过 $O(n)$ `Cat` 扇出给出 `cBr = n+1`）。因此**有界度 $\le 3$ 与 `Cat` 共享自身不单独阻塞高冷秩**；纯 UTLC 维持 `cBr <= 2`（累计 `1,219` 次实测零突破）精确依赖两条开放对抗机制的缺失：（A）三元一维正交自旋重组 `{0^a 1^b 0^c 1}`；（B）以 `dc >= 1` `sub=1` 前缀注入经 `C2` 平方共轭的双重 $F_{(0,1)}^{\mathrm{cpt}}$ 开关。

### 2.2 Davenport–Schinzel 交替阶 $s \le 3$（`ABABA`-free）的“时间 vs 空间”精确切分 `[已证]` + `[证伪]` + `[实测]`

Track B 揭示了为何直接看“时序查询序列”会被误导，而看**空间区段包络**则精确对应 `F2_bound`：
- **时序到达序 `t_leaf_s` 不是 $DS(u, O(1))$ `[证伪]`**：`5–9` 叶字典树上的往返乒乓查询在 `SqAltF0F1_3` 达 `t_leaf_s = 50`、`Depth4SqAlt` 达 `100`、`Comm4_Sq_2` 达 `164`、`Proto52 L_C2^6_lifo` 达 `647`（由于持久化的 `EvalPatTrie` 对命中返回 $O(1)$，此项无妨）。
- **空间分布序 `s_bin_path ≤ F2_bound` 与 `l2r_reg_s` 全程 $DS(m, s \le 3)$ `[已证]` + `[实测]`**：
  - 所有 Tested UTLC：`REALWORLD_BLC` 23 项最坏（`SRT_list_index`: `cBr=2, F2=2, Kc=18, l2r_reg_s=2, l2r_line_s=1`）、`dist_k(2..5)`（全局 $\Theta(3^k)$ 断点在投影后塌缩为 `Kc<=4, l2r_reg_s=1, l2r_line_s=1`）、`Comm4_Sq_2`（`cBr=2, F2=3, skel=3, l2r_reg_s=1`）、`Depth4SqAlt`（`cBr=2, F2=3, Kc=6, skel=3, l2r_reg_s=1`）与 `Proto52 L_C2^6_lifo`（`l2r_reg_s=2, l2r_line_s=1`）全部满足 **`ABAB`-free（`l2r_reg_s <= 2`）与 `ABABA`-free（`max_skel_alt <= 3`）**！
  - 反观 **`BFLW(n=2..5)`** 单次 `1-pt` 求值即逐级爆炸：`cBr = 3 → 4 → 5 → 6`，`F2 = 4 → 5 → 6 → 8`，`l2r_line_s = 6 → 15 → 31 → 63`（$= 2^{n+1}-1$）。

### 2.3 Tarjan 加权 `LINK-EVAL` + `Word64/RLE` 击碎 `unsafe_LS_btree_v1` 至近常数摊还 `45.7 → 48.0 / u` `[已证]` + `[实测]`

Track B 在不破坏 `LS10` Pure-$F^+$ 语义（`38` 项全网包括 `30` 个随机闭项 **`0` 错配**，`120/120` 单元自检全过）的前提下，在二进制 `Cat(L, R)` DAG 上实现三重关联归约（无条件单子塌缩 + `rev`/`lift` 统一并查压缩 + miss 驱动 `_skip_par` 链跳跃），并明确给出 **$O((n+u)\cdot\alpha(n+u))$ 的充要条件组 `(C1)+(C2)+(C3a/b)`**：

1. **`unsafe_LS_btree_v1(k=8..40)`**（$u = 485 \to 7,557$，规模扩增 $15.6\times$）：
   - `Proto 6.1`：`36.01 → 84.80 ram/u`（$\Theta(u^{1.5})$，`+48.79`）
   - `LS10 (AVL+Jez)`：`59.75 → 107.97 ram/u`（$\Theta(u\log^2 k)$，`+48.22`，`bit/u: 19.47 → 73.46`）
   - **`TarjanLS10Net`**：**`45.72 → 47.97 ram/u`**（全程仅增 **`+2.25` ops/u**！`bit/u` 降 $3.78\times$ 至 `19.43`；甚至关闭 `DAG-Safe AVL` 在 $k=40$ 仍仅 **`47.52/u`** vs `LS10` `106.17/u`）！
2. **`dist_k(k=0..8)`**（$u = 283 \to 819$）：`TarjanLS10Net` 稳定在 **`46.42 → 47.97 ram/u`**（全程 `+1.55/u`，优于 `LS10` `57.40 → 64.97`）。
3. **共享非平衡 `Cat` 跳跃脊柱（`D = 32 → 512`）**：`LSRopeEval` 由 `61.00 → 961.00 calls/q`（`449.50 → 8,597.59 ops/q`），而 **`TarjanFPlusEval` 恒平在 `3.97 → 4.00 calls/q`（`21.47 → 24.24 ops/q`，在 $D=512$ 提速 `354.7x`）**！
4. **必要性检验（`SqAltF0F1_3` 边界）**：在 $2.19\text{M}$-bit 高频 `01` 交替串上，`TarjanLS10Net`（`679.30/u`）虽胜 `LS10+Jez`（`1,163.32/u`），但显式保留 DAG-SLP 哈希驻留的 `Proto 6.1`（`BalancedBitSLPArena`）达 `110.10/u`，实证了 **`(C3a)` Word64/RLE** 专治有界游程脊柱而 **`(C3b)` DAG 驻留 SLP** 则是抗高频交替串的必要配套。

---

## 第三部分：回到用户的根本设想 —— $O(\log(n+u))$ Word-RAM 下 EAL 与完整 UTLC 之间有本质鸿沟吗？

综合 Wave 2 全部理论、实验与 Lean 4 证明，我们给出**三层不可动摇的精确回答**：

1. **如果你走 `P3a`（显式/压缩动态 `Bit-SLP` 坐标维护）**：**有本质多项式鸿沟（`[证伪]` + `[已证]` + `[实测]`）**。EAL 严格是 $O(n+u)$（`tests_eal 532/532`, `0` 比特开销），而 `RC2^k_NOT_C2g + MultiQuery` 无条件迫使非 RLE `Bit-SLP` ADT 付出 **$\Omega(u^2)$**，且抗 RLE 的 `Comm4_Sq`（`2.645T` 真翻转）与 `SqAltF0F1` 迫使即便是 `Model W1` 最优 `Gawrychowski` 动态字符串也须付出 **$\Omega(u^{1.58})$**（`Model W2` `Jez` $\Theta(u^{2.16})$）。
2. **如果你走 `P3b`（无坐标物化代数 + `Tarjan + Pow + RLE/DAG` 组合），能走多远？**：
   - **能完全拉平至 $O(n+u)$–$O(u\cdot\alpha(u))$ 的全类（`[机证]` + `[已证]` + `[实测]`）**：典型随机闭项（`820/820` `cBr=0`）、$\Omega$-类对称循环（`8` 节点常数空间）、以及以 `dist_k`、`unsafe_LS_btree_v1`、`RC2^k_NOT_C2g`、`MultiQuery_Term` 为代表的全部 **Mechanism A** 幂次/脊柱杀手——在 `P3b-Det` 与 `TarjanLS10Net` 下均从 $\Theta(u^{1.5}) / \Theta(u^2)$ 塌缩至 **$O(u)$–$O(u \log u)$ / 实测近常数 `~47/u`（理论 $O((n+u)\cdot\alpha(n+u))$ 桥梁已于 `Wave2BreakthroughSpec.lean` `eal_ds3_ls10_poly_bridge` 机证！）**。
   - **若允许 Monte Carlo 随机性（`P3b-KR` 128-bit Karp-Rabin *在求值后*检验尾串相等）**：Mechanism B（`SqAltF0F1(4)`、`Comm4_Sq(2)`）亦一举降至 **$O(u \log^2 u)$**（提速 `45.60x`–`51.58x`）。
   - **真正尚未闭合的最后一道鸿沟（`[开放]` + `[已证]` 障碍）**：
     在**零错误确定性 `O(\log(n+u))`-word RAM** 下，全 UTLC 要追平 EAL 至 $O((n+u)\alpha(n+u))$ 或 $O(u\,\mathrm{polylog}\,u)$ **仍存在两个严格开放缺口**：
     1. **Conjecture D3-B（`cBr <= 2` 全局定界 `[开放]`）**：如 `BFLW(2..5)` 所示，突破 `cBr` 即同时引爆空间 $DS(m, s)$（$2^{n+1}-1$）与 $\mathsf{PSPACE}$ 硬点求值；
     2. **Mechanism B（`SqAltF0F1` / `Comm4_Sq` 的确定性无比特去重 `[开放]`）**：由于 Track C 证明了 **Mal'cev + $[F,F]$ 单性禁止任何有限维线性矩阵指纹**，且未求值 `F-SLP` 稳定子检验为 $\mathsf{PSPACE}$-完全，当前确定性 `P3b-Det` 在 Mechanism B 上仍须支付 $\approx O(u^{1.77})$（对比 EAL $O(n+u)$），能否对受 $\lambda$-可达性支配的非对易双生成元平方树设计出确定性 $O(u\,\mathrm{polylog}\,u)$ 等价判定器，正是最终裁定“**EAL 与完整 UTLC 在确定性 $O(\log(n+u))$-RAM 下是否真无本质鸿沟**”的终极数学试金石。

---

## 第四部分：Wave 2 新增交付与核验索引

- **Wave 2 Track A（P3b 代数与原型）**：`REPORT_WAVE2_P3B.md`、`verify_p3b_breakthrough.py`、`results_wave2_p3b.json`
- **Wave 2 Track B（度-3 税、DS 阶与 TarjanLS10Net）**：`REPORT_WAVE2_DS.md`、`verify_ds_tarjan_tax.py`、`results_wave2_ds.json`
- **Wave 2 Track C（EAL vs UTLC 与 Lean 4）**：`REPORT_WAVE2_LEAN.md`、`Wave2BreakthroughSpec.lean`（`1,343` 行、`88` 公开 / `94` 总定理、`0` 代码 `sorry`、`88/88` `#print axioms` 验证通过）
