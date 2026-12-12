# Addendum 2 四线并行攻坚统一综合报告：信息论深度、极化统计量、对抗下界与方案无关复杂度谱系

> **研究基准与严格证据标签**：本文整合 `research_bk_algebra_bounds` 专属工作区内并行 4 路 Subagent 的验证成果与新增联合机证模块 `Addendum2Synthesis.lean`，严格区分：
> - `[机证]`：Lean 4.24.0 零代码 `sorry`、零自定义公理机器证明并经 `#print axioms` 审计；
> - `[已证]`：经严格数学推导确立的无条件或指定前提下界/上界定理；
> - `[实测]`：经可复现脚本实际运行并记录于 JSON / 控制台输出的观测数据；
> - `[证伪]`：被显式构造反例否定的猜想/模型；
> - `[开放]`：尚未封闭的精确理论边界。

---

## 总览：跨战线核心突破与资产清单

| 研究战线 / 模块 | 核心突破与定性裁决 | 核心产物与验证状态 |
|---|---|---|
| **Track 1（信息论 / 博弈语义上界）** | 形式化极化充分统计量 $\sim_{\mathrm{pol}}$ 与底向上收缩 `contractPol`；机证 Kraft 等式与骨架结构熵通用上界 $H_{\mathrm{skel}} \le 2 B_{\mathrm{rank}} \le 2\,\mathrm{F2\_bound} \le 2^{g+1}$；完成 4 类规则归纳信息注入账本（`19` 项 / `1,059,582` 边零 Kirchhoff 违例）；以 Pure-$F^+$ `BFLW_QBF(n=2..5)`（`dc=0`）证明局部 `F4 + Kirchhoff + dc` 计数**不足以**单独限制 `cBr`，将问题精确收窄至**跨坐标因果拷贝税不变量** | `REPORT_TRACK1.md`<br>`Track1InfoBounds.lean`（552 行，13 公开 / 20 总定理，`exit=0`）<br>`verify_track1_info_ledger.py` → `results_track1.json` |
| **Track 2（平均情况与计算受限复杂度）** | 在 **820 个随机闭 $\lambda$-项**（均匀、非平凡 $u\ge 20$、STLC、组合子基）实证 **820/820 满足 `cBr == 0, H_proj == 0.0`**（818/820 `HYB` 100% 走通零物化快路径 `O(n+u)`）；实证 `SRT-23`（`max cBr <= 1`）与 `uni.blc` H1/H2（`cBr=0`）；严格证明并验证 $\Omega$-类对称循环 `LS10 HYB` 6 步同构（`8` 节点、`0` `bit_len`、严格 $O(u)$ 工作）与 $\Delta K$-Nets 12 节点常数空间；揭示 `closed_lam_opt` 提速与破坏全局 Kirchhoff 势的精确权衡；建立三元信息分离（典型 vs 规范冗余/脊柱杀手 vs 逻辑深 BFLW） | `REPORT_TRACK2.md`<br>`eval_track2_average_bounded.py` → `results_track2.json` |
| **Track 3（对抗下界、非顺从性与 `cBr ≥ 3`）** | 构造线性步纯 $\lambda$-项 `RC2^k_NOT_C2g`（$u=13k+56, dc=4$），将坐标比特流从 $2^{\Theta(u^{0.58})}$ 推进至**满指数 $2^{\Theta(u)}$**（`3·2^k+k+3` 比特及 `HYB fml=∞` 下整数 `slot = 2^{k+1}+k+3`），强制显式 `Bit-SLP` 动态串 ADT $\Omega(u^2)$（抗 RLE 情形由 `Comm4_Sq(2)` `alt = 2.645e12` 守住 $\Omega(u^{1.58})$）；核查 `arXiv:2610.18360` 机制与 4 重纯 $\lambda$ 阻塞；115 次新对抗搜索累计 **1,219 次 `0` 突破 `cBr >= 3`**；严格阐明**度-3 局部收缩直径障壁**为何阻断 `Pǎtrașcu–Demaine` 向无限制 `Model W1` $\Omega(u\log u)$ 的直接归约 | `REPORT_TRACK3.md`<br>`hunt_track3_adversarial.py` → `track3_results.json`<br>`test_multiquery_and_distk_exact.py`, `analyze_rc2_and_distk.py` |
| **Track 4 & 联合综合（模型谱系与 Lean 4）** | 建立机器模型（`FixedWordRAM ⊊ Model W3 ⊊ Model W2 ⊊ Model W1`，兼含 `BitRAM` 与 `PointerMachine`）× 算法范式（`P1 / P2 / P3a / P3b`）方案无关 `inf/sup` 谱系；机证单侧射线上 `subsetProd` 塌缩 vs 双侧共轭暴露、Kirchhoff 规范零环路熵、DPDA 逻辑深度展开及 `Model W3` 不可能性，并在 `Addendum2Synthesis.lean` 联合 `Track 3` 紧致化为 **$\Omega(u/\log u)$ 字/节点（$2^{\Theta(u)}$ 线性步紧致版）** | `REPORT_TRACK4.md`<br>`BKModelHierarchySpec.lean`（899 行，60 公开 / 66 总定理）<br>`AuditTrack4Axioms.lean`<br>`Addendum2Synthesis.lean`（175 行，3 公开 / 7 总定理） |

> **Lean 4.24.0 总体规模验证（本会话实测）**：计入既有 `BKAlgebraBounds.lean`（826 行，36 公开 / 46 总定理/引理）与新增 3 个 Lean 模块，研究目录共含 **`2,452` 行、`112` 条公开（`139` 条总计）机械化定理/引理**，代码区 `0` `sorry`、`0` 自定义公理，经 `#print axioms` 验证全部仅依赖标准核心公理（`[]` / `[propext]` / `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`）。

---

## 一、解开悖论：单群 $[F, F]$ 无双边商 vs 交互网低信息子结构 `[机证]+[已证]`

综合 Track 1 与 Track 4 的理论及 Lean 4 证明，Addendum 2 第一节的核心悖论已彻底闭合：

1. **为什么非平凡观测等价类能绕过 CFP 单性定理 4.3（`[机证]+[已证]`）**：
   尽管 $\langle \mathcal{R}_\lambda^{\mathrm{dc}=0} \rangle = F$ 且 $[F, F]$ 无非平凡**双边群同余**，交互网上的 Pure-$F^+$ 观测关系 $\sim_{\mathrm{pol}}$（`QueryObsEquiv`）之所以能产生丰富的非平凡塌缩，是因为它同时受四重非群论门控约束：
   - **单侧区域门控 $[m, \infty)$（不可共轭性）**：`[机证]` `BKModelHierarchySpec.lean` 中 `one_sided_lifted_context_indistinguishable` 与 `g01_one_sided_upRay1_collapse` / `g01_allGe1_upRay1_collapse` 证明，紧支元 $g_{01} \in F_{(0,1)}^{\mathrm{cpt}} \setminus \{\mathrm{id}\}$ 在一切单侧 `UpRay 1` 通道与 `lift ctx 1` / `AllGe1` 上下文下严格与 `.id` 观测等价；而一旦允许**双侧共轭** $x_0^{-2} g_{01} x_0^2$（`g01_two_sided_conj2_exposes`），它立即把 $\langle 1, \varepsilon\rangle \in \mathrm{UpRay}\;1$ 移至 $\langle 2, [0]\rangle$，彻底暴露差异。
   - **极性与方向分型（`POS`/`NEG`, `rev`, `unpaired` vs `paired`）**：如闭合恒等抽象满足 `closed_id_lam_dup_ann` 与 `closed_id_lam_beta_cancel`（`[机证]`），且在 `Layer-0 fast-start` 下 `MIN_I6_I8_PRE1`、`B_b(0101)` 与 `dc0_M6` 均以 `a3p_evals = 0` 完成归约（`[实测]`）。
   - **HO 无罪性与未读尾等变性（`Theorem F4`）** + **底向上极化压缩 `contractPol`（`[机证]` `Track1InfoBounds.lean`）**：`evalPatTrie_contractPol_preserves`、`contractPol_leafCount_le` 与 `contractPol_branchRank_le` 保证可对局部冷前缀树作保语义极小化，实测在 200 组随机 DAG 上 `0` 错配（`1526 → 1517` 叶），并把 `SqAltF0F1(d=4) PH` 的 `op` 键从 `(cBr=2, F2=2, Kc=4, H_skel=2.0)` 压缩至 `(1, 1, 3, 1.5)`、`evo_1034 PH` 从 `(2, 2, 5, 2.25)` 压缩至 `(1, 1, 3, 1.5)`（`[实测]`）。

2. **四类信息论度量的精准区分（`[机证]+[已证]+[实测]`）**：
   - **普通柯氏复杂度 $K(g_w) \le O(n + \log u)$**：无法区分 $\lambda$-可达网与 $\mathsf{PSPACE}$-完全的 BFLW $F$-SLP $G_\Phi$（两者均有 $O(n)$ 规模生成 DAG）。
   - **Bennett 逻辑深度 / 条件单点解码时间 $T_{\mathrm{pt}}$**：`BKModelHierarchySpec.lean` 机证 `compileLSRope_sqRope_length` 与 `dpdaRun_compileLSRope_exact` 刻画了仅深度 $d$ 的平方回路展开至 $2^d$ 步 DPDA 模拟的深度分离；BFLW $G_\Phi$ 在固定 4-bit 点 `9/16` 上达到 `pt(9/16)_ops = 115,620 → 4,305,544`（$n=2..5$，`[实测]`）并归约 $\mathsf{PSPACE}$-完全性。
   - **规范冗余熵 $H_{\mathrm{gauge}}$（$H^1 = 0$, $I(g_w; \mathrm{NF}) = 0$）**：`kirchhoff_loop_zero_gauge_invariant` 与 `kirchhoff_same_endpoints_zero_path_entropy`（`[机证]`）证明盒深平移的环路贡献恒为 $0$；`B_b(m)`（$m=2..5$，`60` 项 `[实测]`）在同一 3 节点正规形上携带 $H_{\mathrm{gauge}} = m$ 比特 $F_{(0,1)}^{\mathrm{cpt}}$ 熵而 $I(g_w;\mathrm{NF}) = 0$ 且 `PH/HYB` 下 `cBr = H_skel = 0.0`；`subsetProd_fixes_upRay` vs `eager_state_space_exponential_lower_bound`（`[机证]`）证明急切方案必付 $\ge 2^m$ 状态而单侧 `UpRay m` 投影完全零熵。
   - **查询投影熵的双重刻画（$H_{\mathrm{skel}}(T)$ vs $H_{\mathrm{proj}}^{\mathrm{emp}}$ / $H_{\mathrm{proj}}^{\max}$）**：
     - Track 1 在 Lean 4 中机证了全冷字典树的精确 Kraft 等式（`kraftSumPow_eq`）与**骨架结构熵通用上界**（`theorem_skelEntropy_le_two_branchRank`, `theorem_skelEntropy_le_two_f2Bound`, `theorem_skelEntropy_bilateral_ceiling`）：
       $$H_{\mathrm{skel}}(T) := \sum_{\ell \in \mathrm{Leaves}(T)} \frac{|\beta(\ell)|}{2^{|\beta(\ell)|}} \;\le\; 2\, B_{\mathrm{rank}}(T) \;\le\; 2\, \mathrm{F2\_bound}(T) \;\le\; 2^{g+1},$$
       该界完全**独立于叶数 $|T|$ 与压缩边长 `e_slp`**，并在任意深一元梳 `unaryComb k` 上渐近紧（`theorem_unaryComb_exact_entropy`：$H_{\mathrm{skel}} = 2 - 2^{-(k-1)} < 2$，1,000 次随机 trie 测试 `0` 违例，实测 $\max(H_{\mathrm{skel}}/B_{\mathrm{rank}}) = 1.998047$）。
     - 运行期经验访问熵 $H_{\mathrm{proj}}^{\mathrm{emp}} \le \log_2 K_{\mathrm{cold}} =: H_{\mathrm{proj}}^{\max}$ 在非均匀多叶触发时可略超 $H_{\mathrm{skel}}$（如 `Depth4SqAlt(d=5) PH`：`H_skel = 2.0` vs `H_proj_emp = 2.585`；`BFLW_QBF(n=5)`：`H_skel = 6.543` vs `H_proj_emp = 7.131` `[实测]`）。

---

## 二、归纳信息注入账本、平均/受限界与 `cBr` 核心障碍

1. **4 类原生规则归纳账本（Track 1，19 项运行 / `58,522` 步 / `1,059,582` 次边检 `[实测]`）**：
   - `Kirchhoff` 盒深违例 `0`；顶层 `rope_ops.lift` 调用**排他性**属于 `{beta, dup_lam}`（`unexpected_lift_rules = 0`）；`paired`（`dupPos + dupNeg`）唯一产生于 `dup_lam`；子单位 `dup` 诞生（`slot=0, stk≠ε`）**排他性**属于 `{dup_app, dup_lapp, dup_comm}`（`unexpected_subunit_rules = 0`，实测 `evo_1034` 20/20、`L_C2^6_lifo` 2576/2576 均仅来自 `dup_comm`）；且**仅 `dup_comm` 产生跨谱系干涉**。
   - **Addendum 2 §2 开放问题裁决**：局部层面答案是否定的（`[已证]`）：Pure-$F^+$ `BFLW_QBF(n=2..5)` 严格满足 `dc = 0`、Kirchhoff $H^1 = 0$ 与 `Theorem F4`，却仍实现 `cBr = 3..6, H_skel = 3.688..6.543`；全局 $\lambda$-可达性上 `[开放]` 问题精确收窄为：**跨坐标因果拷贝税不变量**（证明在同一冷线上构造 $r \ge 3$ 个互不对易双边切换必向网络注入 $\Omega(2^r)$ 次原生 `dup_comm` 分裂，使其退化为 `AG98 L_C2^6_lifo` 式的 `Way-1` 展开而非 `Way-2` 深冷树）。

2. **平均情况、受限计算与 $\Omega$-对称循环（Track 2 `[已证]+[实测]`）**：
   - **随机闭 $\lambda$-项与实际程序全面塌缩至线性 `zero-pop` 体制**：在 `820` 个随机闭项（均匀 $250$、过滤非平凡 $u\ge 20$ $250$、STLC $u\ge 20$ $200$、随机组合子基 $120$）中，**`820/820` 全部 `cold_B_rank = 0, H_proj = 0.0`**, **`818/820` 在 `LS10 HYB` 中 `100%` 走通零物化快路径**（`max_bit_len = 0`, 均值 `3.61–5.90` ops/步），实际程序 `SRT-23`（`max cBr <= 1`, `HYB+cl+za` `max cBr = 0` 中位 `9.95/u`）与 `uni.blc` H1/H2（`12/12` `cBr = 0, H_proj = 0.0`）亦落入近线性低熵区间。
   - **$\Omega$-类对称非终止循环定理（Theorem T2.3）**：$\Omega$ 在 `LS10 HYB` 下呈严格 6 步同构，维持**恒定 8 活节点、12 条边、0 比特坐标**与严格 **$O(u)$ RAM（`10.67/u`，`HYB+cl+za` `4.67/u`）**（对比 `PH` 在 $u=20,000$ 膨胀至 `20,010` 活绳与 `3,334`-bit 坐标），对应 $\Delta K$-Nets 的 `12` 节点常数空间（`16.36 ms / 100k` 步）；**同时揭示优化悖论（Theorem T2.4）**：`closed_lam_opt` 虽带来 $1.8\text{–}3.8\times$ 提速，但会在 `12/23` 个 `SRT` 项上破坏全局单值整数 Kirchhoff 势 `d`。

---

## 三、线性 $u$ 满指数坐标炸弹 `RC2^k_NOT_C2g`、非顺从性与 `Model W1` 障碍（Track 3 & 联合 Lean 证明）

1. **新构造 `RC2^k_NOT_C2g`（指数 $0.58 \to 1.0$ 突破 `[证伪]+[已证]+[实测]+[机证]`）**：
   闭纯 $\lambda$-项 $T_{\mathrm{exp}}(k) := C_2\,(R_{C_2}^k(\mathrm{NOT}_{\mathrm{lin}})\,P_{\mathrm{mix}})\,X_{\mathrm{self}}$ 在线性原生步 **$u = 13k+56$（恒定 $dc = 4$，全停机）** 下同时制造双线精确爆炸：
   - **Bit-SLP 模式（`PH` & `HYB fml=8`）**：`max_bit_len` $= 3\cdot 2^k + k + 3 = 2^{\Theta(u)}$（$k=40, u=576$ 实测 **`3,298,534,883,371` bits**）；
   - **纯整数槽位模式（`HYB fml=∞`）**：`max_slot` $= 2^{k+1} + k + 3 = 2^{\Theta(u)}$（$k=16, u=264$ 达 `131,091`）。
   - **Lean 4 紧致化结果（`Addendum2Synthesis.lean` `[机证]`）**：`strictLCOIN_fails_linearU_expBitLen` 与 `strictLCOIN_inline_fails_linearU_expSlot` 在 Lean 中无条件证明：只要 `u k ≤ A * k + B` 且 `2 ^ k ≤ bitLen k`，任何常数级对数词预算 `(C_w, c_w)` 均在 `k ≥ 2 ^ max Q0 1` 后失效，将 `Model W3`（`Strict LCOIN`）不可能性从 $\Omega(u^{0.58}/\log u)$ 字紧致化为 **$\Omega(u / \log u)$ 字/节点（$\Omega(u)$ 比特/坐标）**！
   - **RLE 与多查询**：`RC2^k_NOT_C2g` 游程交替数 `alt = 4`（配停机多查询 `MultiQuery_Term` 强制显式非 RLE `Bit-SLP` ADT 达 $\Theta(u^2)$）；而 `SqAltF0F1(3)`（`alt=425,984`）与 `Comm4_Sq(2)`（`len=13.07T, alt=2.645T`, `20.2%` 真比特翻转）封死了仅靠 RLE 的规避路线。

2. **OpenAI 2026 / Kim–Lodha 非顺从性交叉与累计 `1,219` 次冷秩审计（`[已证]+[实测]+[证伪]`）**：
   - `g45_a, g45_b, g68` 及其 3 组交换子、纯 $\lambda$ 复合（`u=70, dc=0, bp=9, infl=6`）证实在纯 $\lambda$ 边权层面可无 `dup_comm` 地编译非交换 $F_{(0,1)}^{\mathrm{cpt}}$ 生成元，但要把 Kim–Lodha（`arXiv:2610.18360`）的有限子集二进递归分裂转化为冷多分支碰撞（`cBr >= 3`），受到闭合恒等体盲区、Kirchhoff+`del0` `ts>=2` 门槛、B1\*-B `dup_comm` 展开律及 Theorem G2b 深度界四重阻断；累计 **1,219 次 UTLC 审计中 `cBr >= 3` 为 `0` 例**，**631 次统一交换子审计中 `[F, F] cBr >= 2` 为 `0` 例**。

3. **为什么无限制 `Model W1` 的 $\Omega(u \log u)$ 下界当前仍 `[开放]`（度-3 局部收缩直径障壁 `[已证]`）**：
   - 虽然广义 `B1*` 的 $\Omega(u)$、`dist_k` 急切 $2^{\Omega(u)}$、`Model W3` 的 $\Omega(u/\log u)$ 字/节点，以及显式 `Bit-SLP` 动态字符串 ADT 上的 $\Omega(u^2)$ 下界已**严格确立**；
   - 但若试图把 Pǎtrașcu–Demaine（2006）部分和/动态连通性 $\Omega(m \log m)$ 细胞探针下界直接归约到**无限制** `Model W1` 的 `Online-BK-EVAL(M, σ)`，由于交互网是有界度数 $\le 3$ 的局部图重写（无运行时数组按址直连 `link/cut`），一次随机访问读写必跨 $\Omega(\log m)$ 条边进行局部交互，导致原生交互步数被迫放大为 $u = \Omega(k \log m)$，从而使 $\Omega(k \log m)$ 细胞探针下界在变量代换后**塌缩回 $\Omega(u)$**！而交互网序列输入熵本身仅 $O((n+u)\log(n+u))$ bits，且无限制算法不一定要走 `Bit-SLP` 字符串 `split`。故无限制 `Model W1` 上的 $\Omega(u \log u)$ 乃至 $\Omega(u^{1+\varepsilon})$ 下界严格保持 **`[开放]`**。

---

## 四、更新后的方案无关 `inf / sup` 复杂度谱系全表（整合 4 战线最新界限）

| 体制 / 基准族 | P1 显式急切（`PLRay`/`AG98_CE`/$\Delta K$-Nets） | P2 压缩急切/规范化（`Forest-TSLP`） | P3a 惰性 `Model W3`（`Strict LCOIN`） | P3a 惰性 `Model W2`（`LS10` / `Proto 6.1`） | P3a / P3b 惰性 `Model W1`（通用 Word-RAM） |
|---|---|---|---|---|---|
| **任意 $F$-SLP（非 $\lambda$ 可达）** | $\Omega(2^n)$ | $\mathsf{PSPACE}$-难（`CWP(F)`） | 不可行 | $\mathsf{PSPACE}$-完全（甚至固定点 `9/16` `[已证]+[机证]`） | $\mathsf{PSPACE}$-完全（非 $\mathsf{P}=\mathsf{PSPACE}$ 无 `PolyRAM`） |
| **一般 UTLC 最坏情况** | $\Omega(2^{\Omega(u)})$ | $\Omega(2^{\Omega(u)})$（`0%–0.7%` hit） | **`[证伪]` $\Omega(u/\log u)$ 字/节点**（`RC2^k_NOT_C2g` `[机证]+[实测]`） | 下界 $\Omega(u)$；上界 modulo `D3-B`/`Γ=O(1)` 达 $O(u\log^2 N)$；无条件 $\mathsf{PSPACE}$ | 下界 $\Omega(u)$（`B1*`），显式 `Bit-SLP` ADT **$\Omega(u^2)$**；无限制 $\Omega(u\log u)$ vs P3b $O(u\,\mathrm{polylog}\,u)$ **`[开放]`** |
| **`RC2^k_NOT_C2g` / `MultiQuery`** | $\Omega(2^{\Theta(u)})$ | 指数非对齐切分 / 冲突 | **`[证伪]` 比特/槽位双线 $\Omega(u/\log u)$ 字**（`3.30e12` bits @ `u=576` `[机证]+[实测]`） | 非 RLE `Bit-SLP` ADT **$\Theta(u^2)$**（`bit_ops/u^2≈0.035..0.038` `[实测]`） | `Bit-SLP` 串分割 **$\Omega(u^2)$**（除非代数/RLE 跳过）；P3b 跳过方式 **`[开放]`** |
| **`SqAltF0F1` / `Comm4_Sq`** | $\Omega(2^{2^d})$ | 指数展开 | **`[证伪]` $\Omega(u^{0.58}/\log u)$ 字**（`[机证]`） | **$\Theta(u^{2.16})$**（`Jez`，含 `20.2%` 真比特翻转抗 RLE `[实测]`） | P3a 含动态串：$\Theta(u^{1.58})$（不可仅靠 RLE 绕开 `[已证]`）；P3b **`[开放]`** |
| **`dist_k` & `dist_unapp_k C2g`** | $\Theta(3^k)$ / $\Delta K$-Nets $\Theta(9^k) = 2^{\Omega(u)}$ | $\Theta(3^k)$（`0.7%` hit） | 未压缩层/二进坐标需 $\Omega(u)$ 比特 (`dist_unapp_k` `[实测]`) | **`dist_k` 近二次**（`dist_12` `1.24 ms`）；`dist_unapp_k C2g` $N=\Theta(3^k)$ 比特 | $O(u\log u)$–$O(u^2)$ |
| **`unsafe_LS_btree_v1(k)`** | $2^{\Omega(\sqrt{u})}$ | $2^{\Omega(\sqrt{u})}$ | `LS10 ck=2` 退化回 **$\Theta(u^2)$** | `Proto 6.1`: $\Theta(u^{1.5})$；**`LS10 ck=0`: $O(u\log^2 u)$**（`[实测]`） | **$O(u \log u)$**（Gawrychowski 动态串 `[已证]`）；`PointerMachine` 多 $O(\log u)$ |
| **`dc=0` / EAL / 典型随机闭项 / `SRT`** | $\Omega(n^2)$ 或 $\Delta K$-Nets 多项式/偶超时 | `t-safe` + 3-Cell Collapse 压入 $O(n+u)$ | 无内嵌指数 `slot` 项可行；通用项需局部指针 | **$O(n+u)$**（`820/820` 随机项 `cBr=0`, `HYB 818/820` 零物化快路径 `[实测]`） | **$O(n+u)$**（`[已证]+[实测]`） |
| **`Omega` 对称非终止环路** | $\Theta(1)$ 空间 / $O(1)$ 每步（`12` 节点 `[实测]`） | $O(1)$ 空间 / 每步 | $O(1)$ 空间 / 每步（`HYB` `8` 节点、`0` `bit_len`、`log u` 计数器 `[实测]`） | $O(1)$ 空间 / 每步（`PH` 膨至 $\Theta(u\log u)$；`HYB` `10.67/u`, `+cl+za` `4.67/u` `[实测]`） | $O(1)$ 空间 / 每步（`[已证]+[实测]`） |
