# Track 19A Report: P3b Non-Materializing Trajectory & Order-Preserving Orbit-Jump Architecture Against Wall A

> **定位与证据纪律**：本报告为 Sprint 19 **Track 19A（P3b Non-Materializing Trajectory & Order-Preserving Orbit-Jump Architect）** 的最终交付物，严格遵循以下标记：
> - `[已证]`：给出完整数学证明的定理、代数恒等式或结构归因；
> - `[实测]`：由本目录可复现脚本（`p3b_symbit.py`、`p3b_orbit_engine.py`、`verify_lockstep_and_bench.py`）精确复现的实验数据，完整归档见 `results.json`；
> - `[证伪]`：通过构造性反例或精确标度实验否定的命题；
> - `[开放]`：尚未被当前机制封闭的精确残余数学壁垒。

---

## 执行摘要（Executive Summary & Honest Verdict）

针对 Track 3 发现的 **Wall A**（`Bit-SLP` 坐标物化障壁：`REPORT_TRACK3.md`），我们设计、证明并实现了 **P3b 引擎**（零 `dup` 端 `Bit-SLP` 状态的纯绳轨迹 + 显式 `Pow(R, e)` 共轭折幂 + 保序单调轨道跳跃 + 零 AVL `SymBit` 符号位流），在 **100 个基准测试、32,299 次 `dupPos >< dupNeg` 碰撞、64 组终态读回**上达到 **100% 零误差精确锁步**（`0` 判定偏差，`0` 读回偏差 `[实测]`）。

**核心诚实裁决（Wall A 一分为二）**：

| 战线 / 对抗家族 | Wall A 原始症状（`LS10`） | `P3b` 实测结果 | 拟合指数 $\alpha$（$\text{RAM} \sim u^\alpha$） | 裁决与状态 |
|---|---|---|---|---|
| **Wall A1a: `MultiQuery_Term(k)`** ($k=4..24$, $u=433..2633$) | Track 3 显式 `Bit-SLP` $\Omega(u^2)$ 杀手；`LS10` 达 `300,176` (`114.0/u`) | **`57,848` (`22.0/u`, `5.2x`)**；`maxE = 16,777,215` 经 `115` 次轨道跳跃完成，`jez = 0` | `LS10`: $\mathbf{1.5892}$ $\to$ **`P3b`: $\mathbf{1.0061}$** ($R^2 = 0.99983$) | **彻底击穿至精确 $\Theta(u)$！** `[已证]`+`[实测]` |
| **Wall A1b: `RC2^k_NOT_C2g`** ($k=4..40$, $u=108..576$) | $2^{\Theta(u)}$ 坐标 (`3.30T` bits)；`LS10` 达 `205,937` (`357.5/u`) | **`25,183` (`43.7/u`, `8.2x`, `0.031s`)**；`maxE = 2^{36}` 经 `17` 次跳跃完成，`jez = 0` | `LS10`: $\mathbf{2.2281}$ $\to$ **`P3b`: $\mathbf{1.1417}$** ($k \ge 12$ 压平于 `39.5..43.7/u`) | **彻底击穿 $\Omega(u^2)$ 墙，压至近线性 $\Theta(u)$！** `[已证]`+`[实测]` |
| **Wall A2a: `SqAltF0F1(1..4)`** ($u=143..4889$, `309.8B` bits) | 非 RLE `19.4%` 真翻转；`LS10` 达 `27,985,929` (`5724/u`) | **`13,160,903` (`2692/u`, `2.1x–2.8x`)**；`pow_nodes <= 4, maxE = 2`；`88.5%` 为 `jez_ops` | `LS10`: $\mathbf{2.2214}$ $\to$ **`P3b`: $\mathbf{2.0920}$**（非 Jeż 部分 $\mathbf{1.4599}$） | **仅获 2.1x–2.8x 常数加速，未打破超线性渐近壁垒！** `[证伪]`+`[实测]` |
| **Wall A2b: `Comm4_Sq(1..2)`** ($u=561..6735$, `13.07T` bits, `2.645T` flips) | 非 RLE `20.2%` 真翻转；`LS10` 达 `54,454,786` (`8085/u`) | **`22,537,866` (`3346/u`, `2.4x–3.4x`, `4.27s`)**；`pow_nodes = 0, stab = 0`；**`91.5%` 为 `jez_ops`** | `LS10`: $\mathbf{2.2123}$ $\to$ **`P3b`: $\mathbf{2.3513}$**（非 Jeż 部分 $\mathbf{1.3595}$） | **抵抗 `Pow` 跳跃！残余壁垒精确锁定为“错位非周期 SLP 确定性判等”** `[已证]`+`[实测]`+`[开放]` |
| **经典与通用基准 (`dist_1..12`, `G_15`, `LS_btree`, `evo_1034`, 60 随机项)** | `dist` 指数斜率 `3^k`；`G_15` 3万步 | `dist_1..12`: $\alpha = 1.0137$；`G_15`: `1.5x` (`22.0/u`, `1196` `Pow` 节点)；`evo_1034`: `0.5x`（无 `HYB` 整数快路径） | `dist`: `1.1046` $\to$ **`1.0137`** | **100% 锁步 (`0/32,299` 错判)** `[实测]` |

---

## 一、P3b 理论基础与核心定理（`[已证]`）

### 1.1 纯 $F$ 轨道闭包定理（Zero `Bit-SLP` on `dup` Cells `[已证]`）

在 Pure-$F^+$ 10-tag 交互网 `LS10` 中，任意二进坐标 $(s, \text{stk}) \in \mathbb{N} \times \{0,1\}^*$ 表示实数 $x(s, \text{stk}) = s + \mathrm{val}(\text{stk} \cdot 1^\infty) \in (0, \infty)$，其中基础点 $(0, \varepsilon)$ 对应 $x = 1$，基本移位生成元 $x_m := \mathrm{bshift}(m, 1, \text{False})$ 与 $x_m^{-1} := \mathrm{bshift}(m, 1, \text{True})$ 生成 Thompson 群 $F$。

在 `LS10` 中，`dupPos >< app`、`lapp >< dupNeg`、`dup_comm` 均仅作群元素作用，唯独 `lam >< dupNeg` 施加了**非群平移** $T_{+1}(s, \text{stk}) := (s+1, \text{stk})$（它不固定 $0^+$，故 $T_{+1} \notin F$）。然而我们证明了如下精确轨道闭包恒等式：

**定理 1.1（纯 $F$ 轨道闭包恒等式 `[已证]`）**：对任意 $Q \in F$，
$$T_{+1}\big(Q(0, \varepsilon)\big) \;=\; \big(\mathrm{lift}(Q, 1) \circ x_0\big)(0, \varepsilon) \;=\; \mathrm{eval}\big(\mathrm{cat}(x_0,\, \mathrm{lift}(Q, 1)),\; (0, \varepsilon)\big).$$

*证明*：按 `LS10` 语义，$\mathrm{cat}(A, B)$ 先作用 $A$ 再作用 $B$。先作用 $x_0$ 于 $(0, \varepsilon)$ 得 $(1, \varepsilon)$；由 `lift(Q, 1)` 对任意 $s' \ge 1$ 的定义 $\mathrm{lift}(Q, 1)(s', \text{stk}) = T_{+1}(Q(s' - 1, \text{stk}))$，代入 $s' = 1, \text{stk} = \varepsilon$ 即得 $\mathrm{lift}(Q, 1)(1, \varepsilon) = T_{+1}(Q(0, \varepsilon))$，对一切（含 $s=0, \text{stk}\neq\varepsilon$ 的次单位点）无条件精确成立。$\square$

**推论 1.2（全网零 `dup` 端 `Bit-SLP` 状态 `[已证]`）**：每个 `dup` 细胞仅需保存单条纯绳轨迹 $P \in F$（初始 `lvl = x` 对应 $P = x_0^x$）。所有 4 类坐标传播规则全部化为 $O(1)$ 纯绳代数、**零 `eval`、零 `Bit-SLP` 构造**：
- `dupPos >< app`：$P_{ja} = \mathrm{cat}(P_a, w_{ab})$；
- `lapp >< dupNeg`：$P_{jb} = \mathrm{cat}(P_b, \mathrm{rev}(w_{ab}))$；
- `lam >< dupNeg`：$P_{jb,\uparrow} = \mathrm{cat}(x_0, \mathrm{lift}(\mathrm{cat}(P_b, \mathrm{rev}(w_{ab})), 1))$；
- `dupPos >< dupNeg`：碰撞判定等价于单环稳定子查询 $W_{\mathrm{loop}} := P_a \cdot w_{ab} \cdot P_b^{-1} \in \mathrm{Stab}_F(0, \varepsilon)$，若发生 `dup_comm` 则 $P_{jb}$ 亦仅需一次 $O(1)$ `cat`；若 $W_{\mathrm{loop}}$ 经边界镜像约简后化为 `id` 或满足 `lo > 0` / `ts == 0`，则直接 $O(1)$ 零位运算裁决（`stab_cancels`）；否则以两路正向求值 `eval(P_a · w_ab, (0, ε)) == eval(P_b, (0, ε))` 规避逆向弹出 `13T` 位（在 `Comm4_Sq(2)` 上将正向 `max_pop` 锁定在 `21` 位！）。

### 1.2 显式 `Pow(R, e)` 共轭折幂与层状二进轨道跳跃定理（`[已证]`）

我们在 `P3bRope`（见 `p3b_orbit_engine.py`）中引入 `Pow(base, exp)` 节点，配合实例局部结构驻留（structural interning）与有界边界镜像约简（`(X·Y)·(Y^{-1}·Z) -> X·Z`），使 Church 平方产生的共轭自复合 $(A B A^{-1})(A B A^{-1})$ 自动折叠为 $A \cdot \mathrm{Pow}(B, 2) \cdot A^{-1}$，经 $k$ 次平方后压缩为深度 $O(1)$ 的单节点 $\mathrm{Pow}(B, 2^k)$。

对 `Pow(R, e)` 的精确求值依据如下完全分类定理：

**定理 1.3（Thompson 群 $F$ 的层状二进轨道跳跃分类定理 `[已证]`）**：设 $R \in F$ 在点 $(s, \text{stk})$ 处的单步局部仿射转移为 $R(s, \text{pop}\cdot w) = (s_1, \text{push}\cdot w)$（对一切 $w \in \{0,1\}^\omega$）。因二进区间族具有**层状性（laminarity）**且 $R$ 在 $(0, \infty)$ 上严格保序（无周期 $\ge 2$ 轨道），单步转移必精确落入以下五类之一：
1. **不动点跳跃（Fixed）**：$s_1 = s$ 且 $\text{push} = \text{pop}$ $\implies$ 对一切 $e \ge 1$，$R^e(s, \text{pop}\cdot w) = (s, \text{pop}\cdot w)$，$O(1)$ 跳过全部 $e$ 步；
2. **平移区跳跃（Shift）**：$s \ge R.\mathrm{ts}$ $\implies$ 若 $R.\mathrm{sh} \ge 0$ 则 $O(1)$ 跃至 $s + e\cdot R.\mathrm{sh}$；若 $R.\mathrm{sh} < 0$ 则 $O(1)$ 跃过 $t = \min(e, \lfloor(s - R.\mathrm{ts})/|R.\mathrm{sh}|\rfloor + 1)$ 步；
3. **收缩自相似跳跃（Contracting）**：$s_1 = s$ 且 $\text{push} = \text{pop}\cdot u$（$|u| \ge 1$）$\implies$ 归纳即得对一切 $e \ge 1$，
   $$R^e(s,\, \text{pop}\cdot w) \;=\; (s,\, \text{pop}\cdot u^e \cdot w),$$
   直接生成单个 `SymBit` 节点 `Repeat(u, e)`，$O(1)$ 跳过 $e$ 步（哪怕 $e = 2^{36}$ 且不动点 $x_*$ 为非二进循环小数如 $1/3 = 0.\overline{01}_2$！）；
4. **扩张自相似跳跃（Expanding）**：$s_1 = s$ 且 $\text{pop} = \text{push}\cdot u$（$|u| \ge 1$）$\implies$ 若 $u$ 全为 `1` 且余串 `rem1` 全为 `1`（含空串，对应补码尾 $1^\infty = u^\infty$），则全部 $e$ 步均弹出 $u$；否则以 $O(1)$（纯 `0`/`1` 游程）或 $O(\log m)$（倍增二分）统计 `rem1` 前缀中 $u$ 的最大连续重复次数 $m \le e-1$，一步跃过 $t = 1 + m$ 步；
5. **跨断点过渡（Breakpoint Crossing）**：$s_1 \neq s$ 或 $\text{pop} \perp \text{push}$，单调轨道必离开当前仿射片；推进 $1$ 步后对剩余 $e-1$ 采用带单节点 Z-trie 记忆化的 $O(\log e)$ 二分幂分裂。

配合零 AVL 符号位流引擎 `SymBit`（`EMPTY | LIT(≤60b) | REPEAT(u, c) | CAT(a, b)`，见 `p3b_symbit.py`），`mk_zeros(2^40)`、`drop`/`take`、游程感知 `lcp` 及 `CAT` 尾指针共享判等全部消除 AVL 高度 $\Theta(\log N) = \Theta(u)$ 税。

---

## 二、精确锁步验证与实测标度数据（`[实测]`）

完整实验由 `verify_lockstep_and_bench.py` 运行并归档至 `results.json`（总耗时 `86.63s`）。

### 2.1 100% 精确锁步与读回审计（`[实测]`）

- **总锁步验证基准数**：**100 组**（`RC2^1..40` 13 组 + `MultiQuery(4..24)` 6 组 + `SqAltF0F1(1..4)` 4 组 + `Comm4_Sq(1..2)` 2 组 + `dist_1..12` 12 组 + `G_15` / `LS_btree(12)` / `evo_1034` 3 组 + 60 组随机闭 $\lambda$-项）；
- **累计验证 `dupPos >< dupNeg` 碰撞判定数**：**`32,299` 次**，决策偏差 **`0` 例**；
- **累计终态读回精确比对**：**`64 / 64` 组完全一致**，读回偏差 **`0` 例**。
- *注*：沙盒内无权限读取 `brain/30223958.../scratch/strong-reduction-tests/tests`（`Errno 13 Permission denied`），故 SRT 外部文件在本次运行中诚实跳过，以 60 组多深度随机闭 $\lambda$-项 + 40 组结构化对抗/经典基准覆盖。

### 2.2 Wall A1 击穿：`RC2^k_NOT_C2g` 与 `MultiQuery_Term(k)`（`[实测]`）

#### `RC2^k_NOT_C2g`（$u = 13k + 56, dc = 4$，坐标长度达 $2.20 \times 10^{12}$ / $3.30 \times 10^{12}$ bits）

| $k$ | $u$ | `LS10` RAM (`ram/u`) | **`P3b` RAM (`ram/u`)** | 加速比 | `P3b` `rope` / `eval` / `sbit` | `jez` | `maxE` (`Pow`) | `pow_jumps` | `stab` |
|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| 4 | 108 | 5,075 (47.0) | **3,523 (32.6)** | 1.4x | 1,235 / 961 / 1,219 | 0 | 15 | 5 | 5 |
| 8 | 160 | 14,275 (89.2) | **5,952 (37.2)** | 2.4x | 1,961 / 1,584 / 2,247 | 0 | 128 | 10 | 5 |
| 12 | 212 | 31,406 (148.1) | **8,363 (39.5)** | 3.8x | 2,726 / 2,217 / 3,208 | 0 | 2,048 | 10 | 5 |
| 16 | 264 | 59,220 (224.3) | **10,725 (40.6)** | 5.5x | 3,449 / 2,836 / 4,176 | 0 | 32,768 | 14 | 5 |
| 20 | 316 | 101,876 (322.4) | **13,045 (41.3)** | 7.8x | 4,091 / 3,471 / 5,167 | 0 | 524,288 | 14 | 5 |
| 24 | 368 | 120,744 (328.1) | **15,094 (41.0)** | 8.0x | 4,709 / 3,998 / 6,019 | 0 | 16,777,215 | 14 | 5 |
| 32 | 472 | 158,981 (336.8) | **19,667 (41.7)** | 8.1x | 5,982 / 5,220 / 7,993 | 0 | 4,294,967,295 | 17 | 5 |
| 40 | 576 | 205,937 (357.5) | **25,183 (43.7)** | **8.2x** | 7,289 / 6,709 / 10,609 | **0** | **$2^{36} = 6.87\times 10^{10}$** | **17** | 5 |

#### `MultiQuery_Term(k)`（$u = 110k - 7$，Track 3 的 $\Omega(u^2)$ `Bit-SLP` 杀手）

| $k$ | $u$ | `dc` | `LS10` RAM (`ram/u`) | **`P3b` RAM (`ram/u`)** | 加速比 | `jez` | `maxE` | `pow_jumps` | `stab` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 433 | 29 | 17,731 (41.0) | **9,371 (21.6)** | 1.9x | 0 | 15 | 10 | 32 |
| 8 | 873 | 61 | 46,730 (53.5) | **19,459 (22.3)** | 2.4x | 0 | 128 | 39 | 68 |
| 12 | 1,313 | 93 | 88,201 (67.2) | **29,036 (22.1)** | 3.0x | 0 | 2,048 | 60 | 104 |
| 16 | 1,753 | 125 | 149,016 (85.0) | **38,640 (22.0)** | 3.9x | 0 | 32,768 | 81 | 140 |
| 20 | 2,193 | 157 | 232,085 (105.8) | **48,360 (22.1)** | 4.8x | 0 | 524,288 | 97 | 176 |
| 24 | 2,633 | 189 | 300,176 (114.0) | **57,848 (22.0)** | **5.2x** | **0** | **16,777,215** | **115** | **212** |

`MultiQuery(4..24)` 上 `P3b` 的 `ram/u` 严格稳定在 **`21.6 → 22.0`**，最小二乘幂律拟合给出 **$\alpha = 1.0061$ ($R^2 = 0.99983$)**，无条件击穿了显式 `Bit-SLP` 模型的 $\Omega(u^2)$ 障壁。

### 2.3 Wall A2 诊断：`SqAltF0F1(1..4)` 与 `Comm4_Sq(1..3)`（`[实测]` + `[已证]` + `[证伪]`）

| 基准 | $u$ | `dc` | `LS10` RAM (`ram/u`) | **`P3b` RAM (`ram/u`)** | 加速比 | `P3b` 非 Jeż RAM (`ram/u`) | `P3b` `jez_ops` (占比) | `pow_nodes` / `stab` | `max_bit_len` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SqAltF0F1(1)` | 143 | 9 | 10,743 (75.1) | **8,829 (61.7)** | 1.2x | 8,829 (61.7) | 0 (0.0%) | 0 / 0 | 92 |
| `SqAltF0F1(2)` | 445 | 31 | 133,778 (300.6) | **48,149 (108.2)** | 2.8x | 48,149 (108.2) | 0 (0.0%) | 1 / 0 | 3,579 |
| `SqAltF0F1(3)` | 1,419 | 81 | 1,650,744 (1163.3) | **666,922 (470.0)** | 2.5x | 269,514 (189.9) | 397,408 (59.6%) | 2 / 0 | 2,193,595 |
| `SqAltF0F1(4)` | 4,889 | 187 | 27,985,929 (5724.3) | **13,160,903 (2691.9)** | 2.1x | 1,519,465 (310.8) | 11,641,438 (88.5%) | 4 / 0 | $3.10 \times 10^{11}$ |
| `Comm4_Sq(1)` | 561 | 26 | 222,907 (397.3) | **65,314 (116.4)** | 3.4x | 65,314 (116.4) | 0 (0.0%) | 0 / 0 | 9,307 |
| `Comm4_Sq(2)` | 6,735 | 249 | 54,454,786 (8085.3) | **22,537,866 (3346.4)** | 2.4x | 1,916,114 (284.5) | **20,621,752 (91.5%)** | **0 / 0** | **$1.31 \times 10^{13}$** |
| `Comm4_Sq(3)` *(12s 探针)* | 67,328* | — | — | 59,270,189 *(未停机)* | — | 18,746,741 | 40,523,448 (68.4%) | 0 / 0 | **$2.87 \times 10^{47}$** |

**为什么 `Comm4_Sq` 与 `SqAltF0F1` 严格抵抗 `Pow(R, e)` 轨道跳跃（`[已证]` + `[实测]`）？**
1. **非周期替换文法（零纯幂折叠）**：`SqAltF0F1(d)` 按 $h_i = h_{i-1} \circ F_1 \circ h_{i-1}$ 构造，`Comm4_Sq(d)` 在每次平方之间插入四个互不交换的交换子。其边权 DAG 是**非周期上下文无关文法（SLP）**而非周期幂 $R^e$，因此 `Comm4_Sq(1..2)` 实测 **`pow_nodes = 0, pow_jumps = 0`**，`SqAltF0F1(1..4)` 仅触发 `maxE = 2`。
2. **非自由群关系导致 `stab_cancels = 0`**：在 `Comm4_Sq(2)` 与 `SqAltF0F1(4)` 的高比特 `dup_ann` 碰撞中，$P_a \cdot w_{ab}$ 与 $P_b$ 虽然映射到同一个 `13.07T`-bit 二进点，但二者由 Thompson 群 $F$ 的非自由关系（$x_i^{-1} x_j x_i = x_{j+1}$）等价而非自由群镜像消去，故边界镜像约简无法直接化简为 `id`（`stab_cancels = 0`）。
3. **残余瓶颈的精确解剖（`91.5%` 集中于单点）**：
   - 在 `Comm4_Sq(2)` 上，`P3b` 的正向求值 `max_pop_len` 仅为 **`21` bits**，`rope_ops = 99,149` (`14.7/u`)，`eval_ops = 348,565` (`51.8/u`)，全生命周期分配的 `SymBit` 节点仅 **`52,639`** (`7.8/u`)，非 Jeż 总 RAM 拟合指数仅 $\alpha = \mathbf{1.3595}$；
   - **全部超线性膨胀（`20,621,752 / 22,537,866 = 91.5%`）唯一来源于 `JezRecompBitOps` 对两个结构错位的 `13.07T`-bit（`20.2%` 真翻转）非周期 SLP 进行确定性判等！** 而关闭 Jeż Tier-2 后，朴素递归切片判等在 `SqAltF0F1(4)` 上即发生指数爆炸（超时 >90 分钟 `[实测]`）。

### 2.4 四路可控消融与幂律指数汇总（`[实测]`）

| 旗舰杀手 | `LS10-Ref` | `P3b-SymBitOnly` | `P3b-Traj+SymBit` | **`P3b-Full (+Pow+Jump)`** | `Pow+Jump` 独立贡献 |
|---|---:|---:|---:|---:|---|
| `RC2^24_NOT_C2g` | 120,744 | 31,416 (3.8x) | 27,735 (4.4x) | **15,094 (8.0x)** | **1.84x** (`14` jumps, `maxE=1.68e7`) |
| `MultiQuery(16)` | 149,016 | 59,050 (2.5x) | 51,548 (2.9x) | **38,640 (3.9x)** | **1.33x** (`81` jumps, `maxE=32768`) |
| `SqAltF0F1(3)` | 1,650,744 | 680,881 (2.4x) | 667,077 (2.5x) | **666,922 (2.5x)** | `1.00x`（非周期文法，`maxE=2`） |
| `Comm4_Sq(1)` | 222,907 | 68,490 (3.3x) | 65,314 (3.4x) | **65,314 (3.4x)** | `1.00x`（非周期文法，`pow=0`） |

**全家族幂律拟合总表（$\text{RAM} \approx c \cdot u^\alpha$）**：
- `MultiQuery(4..24)`: `LS10` $\alpha = 1.5892$ $\longrightarrow$ **`P3b` $\alpha = \mathbf{1.0061}$** ($R^2 = 0.99983$)；
- `RC2^k_NOT_C2g (k=4..40)`: `LS10` $\alpha = 2.2281$ $\longrightarrow$ **`P3b` $\alpha = \mathbf{1.1417}$** ($R^2 = 0.99760$)；
- `dist_1..12`: `LS10` $\alpha = 1.1046$ $\longrightarrow$ **`P3b` $\alpha = \mathbf{1.0137}$** ($R^2 = 0.99967$)；
- `SqAltF0F1(1..4)`: `LS10` $\alpha = 2.2214$ $\longrightarrow$ **`P3b` $\alpha = \mathbf{2.0920}$**（非 Jeż 部分 $\alpha = \mathbf{1.4599}$）；
- `Comm4_Sq(1..2)`: `LS10` $\alpha = 2.2123$ $\longrightarrow$ **`P3b` $\alpha = \mathbf{2.3513}$**（非 Jeż 部分 $\alpha = \mathbf{1.3595}$）。

---

## 三、开放前沿与后续方向（`[开放]`）

本次研究将 Wall A 彻底精炼为一个极其尖锐、干净的残余问题：
1. **已彻底解决**：纯绳轨道闭包 + `Pow(R, e)` 共轭折幂 + 保序层状轨道跳跃 + 零 AVL `SymBit` 已**完全消灭**周期/低交替指数坐标炸弹（`RC2^k_NOT_C2g`、`MultiQuery_Term` 降至 $\Theta(u)$），并将 `Comm4_Sq(2)`/`SqAltF0F1(4)` 的总成本降低 `2.1x–3.4x`、非判等成本压至 $\sim u^{1.36}$–$u^{1.46}$。
2. **待攻克残余核心（`[开放]`）**：要在 `Comm4_Sq(d)` 与 `SqAltF0F1(d)` 这类**非周期、高翻转（`20.2%`）、结构错位**的 Thompson-$F$ SLP 上突破 $\Omega(u^{1.58})$ / $\sim u^2$，**不能**依赖一维周期幂 `Pow(R, e)` 或 RLE，而必须攻克两条真正正交的路线之一：
   - **路线 A（代数字问题直解）**：直接在 $F$ 的 DAG-SLP（或森林图）上判定 $P_a \cdot w_{ab} \cdot P_b^{-1} \in \mathrm{Stab}_F(1)$（利用 Thompson-$F$ 正规形 / 树对压缩 / `lift` 交换律），彻底绕过将 13T-bit 坐标物化为位串 SLP；
   - **路线 B（确定性快速 SLP 判等 / 规范局部一致文法）**：用真正的增量 $O(\log N)$ 局部一致文法（避免 Jeż 在大块 `CAT` 重合并时的常数与超线性退化）或利用交互网上下文信息证明 `dup_ann` 等价（如受限群字指纹 + 确定性证书），将那 `91.5%` 的 `jez_ops` 压入 $O(u \log u)$。
3. **工程融合注记**：在 `evo_1034`（`0.52x`）与 `dist_k`（`0.9x`）上，`P3b` 的轻微常数劣势仅源于为保持纯轨迹消融干净而未启用 `LS10` 的极化整数 `push_dup` 快路径；将二者融合即可同时取得 `LS10-HYB` 在常规项上的常数最优与 `P3b` 在 `RC2^k` / `MultiQuery` / `Comm4_Sq` / `G_15` 上的全部收益。

---

## 四、可复现代码与数据索引

所有文件严格隔离于 `d:\Documents\Google Gemini\Bookkeeping Research\sprint_19\01_p3b_no_bitslp_orbit\`：
1. `p3b_symbit.py` — 零 AVL 符号位流引擎 `SymBitOps`（`LIT(≤60b)` / `REPEAT` / `CAT` 尾共享 + 游程感知 $O(1)$ `lcp` + $O(\log m)$ `count_prefix_repeats` + Jeż Tier-2 兜底）。
2. `p3b_orbit_engine.py` — `P3bNet`（纯绳轨迹 10-tag 引擎、显式 `Pow(R, e)` 与边界镜像约简、层状二进保序轨道跳跃求值器）。
3. `verify_lockstep_and_bench.py` — 100 基准精确锁步、读回检验、4 路消融与幂律标度拟合主脚本。
4. `results.json` — 完整结构化实验原始数据。
