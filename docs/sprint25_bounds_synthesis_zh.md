# Sprint 25 — 形式化上下界十线总攻综合报告（`Candidate 101` / `s8s10-cdd101`）

> **独立全量 Lean 4.24.0 复验结果**：**`10 / 10` 新模块一次性通过**，`24,973` 行、**`865` 条公开定理（`960` 条总计）**、`0` 外部导入（纯 `Init` 零 Mathlib）、`0` 错误、`0` 警告、`0` 输出字节、`0 sorry`、`0` 自定义公理、`0 native_decide`（离线全量编译 `56.85 s`）。
> 叠加 `s8s10-cdd101` `v3.0` 现有 `35` 模块后，项目 Lean 4.24.0 机证库累计达 **`45` 模块 / `67,133` 行 / `2,613` 条公开定理（`2,846` 总计）**。

---

## 1. 全量 10 模块独立复验总表 `[机证]`

| 轨道 | 方向 | Lean 4.24.0 独立模块 | 行数 | 公开 (+私有) 定理 | 编译耗时 | 核心报告 |
| :--- | :--- | :--- | ---: | :---: | ---: | :--- |
| **25A (`U1`)** | 极性翻转与层流 `PolyRAM` | [PolarityFlipParametricBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/01_polarity_flip_polyram/PolarityFlipParametricBounds.lean) | `2,130` | `84 (+12)` | `3.64 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/01_polarity_flip_polyram/report.md) |
| **25B (`U2`)** | 吸收复合与扇谱系二分 | [AbsorbingCompAndLineageBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/02_absorbing_comp_lineage/AbsorbingCompAndLineageBounds.lean) | `1,248` | `43 (+13)` | `1.96 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/02_absorbing_comp_lineage/report.md) |
| **25C (`U3`)** | `Pure-F+` 可达 SLP vs `CrossCut` | [FPlusReachableSLPBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/03_fplus_vs_crosscut/FPlusReachableSLPBounds.lean) | `2,308` | `127 (+0)` | `4.75 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/03_fplus_vs_crosscut/report.md) |
| **25D (`U4`)** | 非交换带权并查集 $O(m\alpha(n))$ | [WeightedUFAndCertDAGBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/04_weighted_uf_cert_potential/WeightedUFAndCertDAGBounds.lean) | `3,757` | `133 (+0)` | `7.73 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/04_weighted_uf_cert_potential/report.md) |
| **25E (`U5`)** | 分层类型与反馈复杂度谱系 | [StratifiedBKHierarchy.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/05_stratified_type_hierarchy/StratifiedBKHierarchy.lean) | `2,718` | `105 (+28)` | `6.10 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/05_stratified_type_hierarchy/report.md) |
| **25F (`L1`)** | 闭 UTLC 割宽汇聚与守恒律 | [ClosedUTLCCutConcentration.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/06_closed_utlc_w3_concentration/ClosedUTLCCutConcentration.lean) | `964` | `33 (+5)` | `2.25 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/06_closed_utlc_w3_concentration/report.md) |
| **25G (`L2`)** | 动态 Cell-Probe 与路由税 | [CellProbeChronogramAndRouting.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/07_cellprobe_chronogram_bounds/CellProbeChronogramAndRouting.lean) | `4,825` | `96 (+23)` | `16.96 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/07_cellprobe_chronogram_bounds/report.md) |
| **25H (`L3`)** | `Pure-F+` 复杂度归约网 | [FPlusComplexityReductions.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/08_fplus_complexity_reductions/FPlusComplexityReductions.lean) | `3,384` | `104 (+1)` | `7.63 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/08_fplus_complexity_reductions/report.md) |
| **25I (`L4`)** | Myhill–Nerode 商空间与历史 GC | [MyhillNerodeBKQuotient.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/09_myhill_nerode_quotient/MyhillNerodeBKQuotient.lean) | `1,988` | `80 (+3)` | `2.88 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/09_myhill_nerode_quotient/report.md) |
| **25J (`L5`)** | 四层大统一主定理与上游审计 | [FourLayerBoundsMaster.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/10_unified_bounds_bridge/FourLayerBoundsMaster.lean) | `1,651` | `60 (+10)` | `2.95 s` | [report.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_25/10_unified_bounds_bridge/report.md) |
| **合计** | **10 / 10 全通** | **`0` imports / `0` sorry / `0` axioms** | **`24,973`** | **`865 (+95) = 960`** | **`56.85 s`** | — |

---

## 2. 上界前沿核心突破与重要证伪

### 2.1 非交换 Thompson 群 $F$ 带权并查集完整 $O(m\cdot\alpha(n))$ 与 Conjecture B 编译桥（`25D`）`[机证]`
- **完整 CLRS §21.4 / Tarjan–van Leeuwen 反阿克曼势能**：在零 Mathlib Lean 4 中首次对**非交换群**（并用 Thompson 群 $F$ 显式实例化且机证 $x_0 x_1 \neq x_1 x_0$）机证 `findCompress_amortized_alpha`、`unionByRank_amortized_alpha` 与全程望远镜求和 `uf_amortized_alpha_bound`（$\le m(3\alpha(n)+5)$），同时机证 `findHalve` 精确非交换正确性与 $\Phi$-单调性。
- **持久化共享 `rc > 1` 击穿 $\alpha(n)$ 与挽救定理**：构造二项按秩森林 `binomialForest G k`（$n=2^k$），机证回滚型持久化共享强制精确代价 $m(\log_2 n + 1)$，严格击败任意 $m\cdot C\cdot(\alpha(n)+1)$（`sharing_obstruction_breaks_alpha`）；机证单所有权 `rc == 1` 与写一次全局表 `OnceLockStore` / 语义纯内部压缩均恢复均摊界。
- **Conjecture B 编译器（`certDAG_conjectureB_bridge` / `certDAG_alpha_bridge`）**：将任意可达子问题数 $|\mathcal{R}(D, Q)|$ 界直接编译为确定性 Word-RAM 时间界；特别地，线性 $|\mathcal{R}(D,Q)| = O(|D|)$ 直接编译为 $O(|D|\cdot\alpha(|D|) + |Q|)$！

### 2.2 极性翻转、吸收复合与 `PhaseShiftedCrossCut` 的三重证伪与精确替换（`25A`, `25B`, `25C`）`[机证 + 证伪 + 实测]`
Sprint 25 用极高标准**一举证伪了三个过强的朴素上界猜想**，并用更深刻、真正成立的结构不变量替换了它们：
1. **证伪全局常数反转深度 $R_{\mathrm{rev}} = O(1)$ 与对数 `rcNst`（`25A`）**：实测 `SqAltF0F1(1..3)` 上 $R_{\mathrm{rev}}^{\mathrm{own}} = 2, 4, 8$，且 `rcNst = Θ(u)`。`25A` 机证：若无额外约束，仅 `8 + 7k` 大小的 Pure-$F^+$ DAG 即可强迫 $\ge 2^k$ 分片（`exp_piece_splitting_lower_bound`）；**但只要抵消接缝满足层流/可加不变量（`laminar_unbounded_revDepth_polyram`），即便线性 $R = \Theta(N)$ 依然保持确定性 `PolyRAM`！**
2. **证伪普适 `max_pop ≤ 21` 与无 Level-A `Fan Type-3`（`25B`）**：在 `126,762` 个闭 UTLC 项的红队搜索中，找到 Level-A `Fan Type-3 > 0` 的全局极小闭项 `D (λx. D (λy. x))`（`size=13`，强正规化至 `I`，且 `W_piece=1, cBr=0, Cat T3=0`，证明 Level-A 别名与 Level-B 扇出完全正交）；并发现闭项 `Conj_Sq(d)` 通过单向 `rev=True` 逆把 `max_pop` 推至 `10,982,682`（`99.9965%` 压缩前导零、`leaves=1, cBr=0`）。同时 **`0 / 126,762` 闭项突破 `cBr ≤ 2` 或触发双边 `Cat Type-3`**，`25B` 机证无双边 `Cat Type-3` $\implies$ 确定性 `PolyRAM`（与 `bflwLayer k` $2^k$ 分片下界严格对照）。
3. **证伪“仅凭 `Pure-F+` 语法可排除 `PhaseShiftedCrossCut`”（`25C`）**：通过 $\iota(0)=x_1^{-1}, \iota(1)=x_0 x_1^{-1}$ 机证任意 `S0` SLP 零膨胀（$g+2$）嵌入 `Pure-F+` (`S1`)，实测击穿 `v3.6` 副本至精确 $\Theta(g^2)$（`OLS α = 2.0028`）。**真正保护闭 UTLC Mechanism B（`Comm4_Sq(4)` 达 $5.45\times 10^{182}$ bit 仍近线性）的是两大不变量**：
   - **普适 Rank-2 平方脊柱律**：跨 9 个 $u$ 量级与 182 个 $N$ 量级恒满足 $(\log_2 N)^2 / u \in [0.254, 0.313]$；
   - **脊柱 + 有界包装残余几何**：结合上述脊柱律，`25C` 机证 `mechanism_b_spine_wrapper_near_linear`（确定性 $O(u \log u)$）与 `S1 → S4` 三分支二分定理。

### 2.3 内核形式化 System F 双相变谱系（`25E`）`[机证 + 证伪]`
- 机证四层严格谱系：`Stratum 0 EAL`（严格 $O(n+u)$ 零 BK）$\subsetneq$ `Stratum 1 Abelian/Pow Mechanism A`（$2^{\Omega(u)}$ 比特深下仍精确 $O(N \log N)$ / 词 RAM 线性）$\subsetneq$ `Stratum 3 Rank-2 System F Mechanism B`。
- 在 Lean 4 内核中从零形式化 Church-style System F 类型推导，**机证 `SqAltF0F1` 核心项严格 Rank-2 可类型化、零自应用、非 STLC、有限 β-停机且激活非交换 Mechanism B**，证明 Mechanism B 根本不需要 `Y` 或发散；并机证 STLC 类型阶非单调性反例。

---

## 3. 下界前沿与大统一核心突破

### 3.1 开放边界 #2 惊人反转：纯闭 UTLC 的指数收缩与移位一致守恒律（`25F`）`[机证 + 实测]`
在尝试用 $dc > 0$ 闭 $\lambda$-环路把 $\Omega(k)$ 比特状态汇聚到 $B = O(1)$ 边以击穿纯 UTLC 上的表示无关 `Model W3` 时，`25F` 反向发现了 S8S10 闭 $\lambda$-项的三重保护机制：
1. **$\beta$-共轭指数支撑收缩（`theorem_betaConjIter_exponential_contraction`）**：任何支撑于 $(0,1)$ 的权重（如 `B_b(x)`）在 $n$ 层 `lam >< app` 共轭下永不逃逸进 `UpRay 1`，支撑反而指数坍缩进 $(0, 2^{-n})$；
2. **`dc > 0` 亚单位 `dup_lam` 无条件盲区（`theorem_dup_lam_lift_blocks_F01Cpt`）**：`lam >< dupNeg` 将全部探针（含亚单位 `dup`）整体抬升至 `UpRay 1`，实测 `24/24` 组 `dc > 0` 探针对 `B_b(x)` 全部失明（`1/4` 可区分迹）；
3. **移位一致 $B$-边守恒律（`Model W3` 上界，`theorem_exp_family_impossible_const_B_shift_uniform`）**：任何具有 $B$ 条移位一致变权边且移位有界 $S_{\max} \le Ak+B_0$ 的同拓扑族，均可装入每边 1 字的无指针 `Model W3` 机，绝不可能编码 $2^k$ 个可区分状态！
- 与之形成锋利对照：无 $\lambda$-作用域约束的 `Pure-F+` 在单边 `B = 1` 上仅需长度 $\le 4k$ 的 `UpRay 1` 凸包族（`h = x_0^2 x_2^{-1} x_1^{-1}`）即可彻底击穿表示无关 `Model W3`（`theorem_pure_fplus_4k_bump_kills_rep_independent_W3`，较 Wave 4 紧 3 倍）。

### 3.2 动态 Cell-Probe Chronogram、度-3 路由税与 `BRG_k` 零税逃逸（`25G`）`[机证 + 实测]`
- 零 Mathlib 完整机证：**共享指针两方通信模拟**（共享指针无法绕开信息论）、**Pătraşcu–Demaine 二进信息传递树 $\Omega(N\log N)$**、**Fredman–Saks 1-bit 读写 Chronogram $\Omega(N \log N / \log\log N)$**（利用纯自然数汉明球引理 $8^{10} < 2^5 \cdot 7^9$）。
- **机证度-3 交互网路由税坍缩**（`theorem_routing_tax_collapse_to_linear_u`）：经典随机访存 $\Omega(q\log k)$ 下界在度 $\le 3$ 网上因路由开销 $u \ge \Omega(q\log k)$ 而坍缩回线性 $\Omega(u)$；同时证伪朴素 Dyck/LIFO 与单位速游走。
- **重大正面构造——位反转格雷码（`BRG_k`）倍增脊柱梳**：机证总步数严格 $2N - k - 2 < 2N$（零路由税！），却在每个二进节点上保持严格 1-to-1 交错（总信息传递 $(k-1)2^{k-1}+1 = \Omega(N\log N)$），且机证 `{x_0, x_1}` 即可把动态部分和精确嵌入 `Pure-F+`（`theorem_thompson_F_pure_fplus_embeds_partial_sums`）。

### 3.3 `Pure-F+` 复杂度归约网、Myhill–Nerode 商空间与四层大统一（`25H`, `25I`, `25J`）`[机证 + 实测]`
- **归约网（`25H`）**：机证 `SLP-EQ ≤_lin FPlusStabilizer`（仅用 `{x_0, x_1, inv, comp}`，零 `lift`/`pow`，大小 $|G|+9$）、`FPlusWordEq` 有限断点刚性、`PolyRAM`+可达保持归约 $\implies L \in \mathsf{P}$；审计实证 `CVP`（$2^{64}$ 路径菱形 DAG）原生步数严格线性 `u = 1,391` 且 `dup_comm == 0`，而 Church `QBF` 无条件支付 $u \ge 2^n$ 展开税。
- **Myhill–Nerode 商空间（`25I`）**：机证 $\mathcal{H}/{\sim}$ 的最小性泛性质、五级等价严格精化链（每级均含机证分离见证）、各片段精确商指数（含“状态数 $2^{2^b}$ vs `Pow` 压缩只需 $b$ bit”的形式分离），以及 4 种在线历史 GC 剪枝严格保持配对语义与调度无关合流（将周期死前缀从 $\Theta(t)$ 坍缩为 $O(1)$）。
- **四层大统一与上游审计（`25J`）**：机证 $(n,f)\to u\to u+b\to T_{\mathrm{RAM}}$ 完整可组合主定理 `theorem_four_layer_master_unification` 及五级模型分离；完成对上游 `s8s10-bookkeeping`（1,498 文件，零 `sorry`）四项公共义务的现状盘点，并锁定衔接 `Candidate 101` 所需的精确 5 条桥接引理 `B1–B5`。

---

## 4. Sprint 25 之后极度收窄的终极 `[开放]` 边界

经过 Sprint 25 的 10 线精准切割，剩余的未知领域已不再笼统，而是收敛为 **4 个极其锋利的数学命题**：

1. **上界核心（`allAPP` 闭 UTLC 无双边 `Cat Type-3` / 有限残余几何）`[开放]`**：能否从 S8S10 闭 $\lambda$-项的线性端口与作用域规则出发，无条件证明任意闭 UTLC 规约都满足（三者任一即可立即导出全局确定性 `PolyRAM` / 近线性）：
   - `25A` 的**层流/可加抵消接缝不变量**；或
   - `25B` 的**无双边 `Cat Type-3`（有界有效分支 $B_{\mathrm{total}} = O(N\operatorname{polylog} N)$）**；或
   - `25C` 的**脊柱 + 有界包装 `Transport` 残余几何（$|T| = O(u\operatorname{polylog} u)$）**。
2. **下界核心 I（纯闭 UTLC 非移位一致 `dc > 0` 环路与 `Model W3`）`[开放]`**：在排除移位一致边权之后，纯闭 UTLC 是否能借助 $dc > 0$ 环路在 $B = O(1)$ 条边上合成类似 `25F` 长度为 $4k$ 的 `UpRay 1` 多凸包族？
3. **下界核心 II（`BRG_k` 梳从 `Pure-F+` 到 1-bit `ANN`/`COMM` 与闭 UTLC）`[开放]`**：`25G` 的 `BRG_k` 零路由税逃逸若从整数槽位读出收紧为真实 S8S10 的 1-bit `ANN`/`COMM` 等价测试，且要求由闭 UTLC 在 $u = O(N)$ 内生成，是否仍保持 $\Omega(u \log u / \log\log u)$ Cell-Probe 下界？
4. **上游端到端语义闭环 `[开放]`**：完成上游 `s8s10-bookkeeping` 剩余的 `hasRootLambdaCopy` 与非仿射逆向 $\beta$ 覆盖（`O1–O4`），并落地 `25J` 规格中的 `B1–B5` 桥接引理。
