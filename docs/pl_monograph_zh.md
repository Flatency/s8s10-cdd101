# 面向 PL 学者的技术综述：交互网上的局部、高效、强合流最优 λ-规约记账设计（S8S10 / Prototype 6.1）

> **目标读者**：熟悉无类型 λ-演算（UTLC）、强 β/βη-规约、线性逻辑 / EAL 与基本 Lafont 交互网（Interaction Nets）概念，但此前未接触过本项目内部术语的程序语言（PL）研究者。  
> **证据分级约定**：全文所有论断均严格标注其可验证状态——`[机证]`（已由 Lean 4.24.0 机械化证明，0 `sorry`、0 自定义公理）、`[已证]`（严格数学证明）、`[实测]`（经真实编译/基准验证的实验结果）、`[证伪]`（明确构造反例否定的路线）、`[开放]`（唯一残留的开放理论猜想）。

---

## 1. 问题与动机：交互网最优规约的“三难困境”

在 λ-演算的实现理论中，**Call-by-Need**（惰性求值，如 GHC）可以避免重复求值同一个*闭项*或*值*，却无法共享**出现在 λ 抽象体内部**的高阶红式（redex）。Jean-Jacques Lévy 在 1978 年刻画了理论上的极限——**最优规约（Optimal Reduction）**：把来自同一源红式的整个红式家族（redex family）合并为**单次 β-归约步**，绝不重复计算任何可共享的子工作。

1990 年，John Lamping 发现了在 **Lafont 交互网** 上实现 Lévy 最优规约的图归约算法。交互网具有 PL 学者梦寐以求的并行语义性质：
- **严格局部改写**：每条规则只涉及通过主端口（principal port）直接相连的一对节点（active pair）；
- **一步强合流（Strong Confluence）**：任意两对不相交的主动对可以任意顺序或完全并行地规约，最终结果严格唯一；
- **显式共享与垃圾回收**：复制由扇节点（fan / `DUP`）显式驱动，丢弃由擦除子（eraser / `ERA`）局部传播。

然而，过去三十余年间，交互网上的 λ-归约一直困在一个棘手的**三难困境（The Interaction Superiority Trilemma）**中：

```mermaid
flowchart TD
    G["理想目标：完整交互优越性\n完整 UTLC + 最优共享 + 局部并行 + 高效低开销"]

    C1["路线 A：无记账直接翻译\n如 HVM3 / IC / EAL 编码"]
    C2["路线 B：保 UTLC 正确性但放弃最优性\n如非最优闭项复制 / 运行时回退"]
    C3["路线 C：传统记账最优规约\nLamping 1990 / AG98 / Lambdascope"]

    G -.-> C1
    G -.-> C2
    G -.-> C3

    C1 --> R1["保最优性与线性速度\n但直接对译仅限 EAL 表达力\n跑一般 UTLC 会出现错误湮灭"]
    C2 --> R2["支持完整 UTLC\n但丧失高阶红式共享与部分求值\n退化为普通图归约"]
    C3 --> R3["保完整 UTLC 与 Lévy 最优性\n但记账 BK 开销最坏呈指数级爆炸\n且历史实现常依赖全局状态或复杂括号规则"]
```

这一困境的核心症结在于**记账（Bookkeeping, 简称 BK）**：为了区分“两个相遇的复制扇 `DUP+` 与 `DUP-` 究竟是来自同一次复制（应当**湮灭**合并），还是来自两次独立复制（应当**交换**穿透）”，算法必须在网络中维护精确的层/路径上下文。传统算法在极端 λ-项上，其纯记账开销甚至可以相对于原生 β/扇交互步数 $u$ 呈**指数级膨胀**（而不仅仅是相对于 Lévy 家族数）。

**本工作的核心目标**：回答一个自 Asperti–Guerrini（1998）以来悬而未决的系统与理论问题——

> **能否在严格极化的 Lafont 交互网上，设计出一套零全局表、局部并发友好、对 EAL 片段零额外开销、在完整 UTLC 上消除所有已知指数级 BK 爆炸，并经过机械化形式证明与原生多核落地验证的最优规约记账算法？**

---

## 2. 问题本质：为什么“扇”会撞车，且为何一切“急切记账”都已证伪？

### 2.1 从 `DUP+ >< DUP-` 撞车到二进区间模型

当一个正向扇出 `DUP+` 与一个负向扇入 `DUP-` 通过主端口迎面相撞时，交互网必须在两种截然不同的拓扑改写之间做二选一（见 **Figure 1A**）：
1. **湮灭（Annihilation）**：两者属于同一源共享边界——两个扇直接抵消，左右辅端口两两直连，不新增任何节点，完美保留共享；
2. **交换（Commutation）**：两者属于相互独立的共享边界——两个扇相互穿透，裂变成一个 $2 \times 2$ 的四扇网格。

![Figure 1. Optimal Sharing Collisions, Dyadic Interval Semantics, and Lazy GCSafeRope](./figures/fig1_dyadic_bk_geometry.png)

如果只给每个 `DUP` 贴一个**普通整数层号**（Lamping 原始的 flat level），系统会在某些嵌套高阶项上**必然算错**。代数本质在于：扇穿过 `lam` 与自身嵌套所生成的共享重排代数并非常交换加法群，而是**非阿贝尔的 Thompson 群 $F$**（生成元 $B_i$ 满足 $B_i \cdot B_{i+1} \neq B_i \cdot B_i$），叠加表示 dereliction 的单纯余面算子 $C_i$。

因此，正确的语义域是半直线 $[0, \infty)$ 上的**精确二进区间（Dyadic Interval）**（见 **Figure 1B-1**）：
$$I = (s, b) \;\longleftrightarrow\; \bigl[\,s + 0.b,\; s + 0.b + 2^{-|b|}\,\bigr) \subset [0, \infty), \quad s \in \mathbb{N},\; b \in \{0,1\}^*.$$
其中整数槽位 $s$ 对应嵌套深度，有限比特串 $b$ 对应在同一深度下被反复二分的精确子区间。两个扇撞击时，只需比较它们经过连线映射后的二进区间 $I_a'$ 与 $I_b'$：
- $I_a' = I_b'$：精确湮灭；
- $I_a' \cap I_b' = \emptyset$：精确交换；
- $I_a' \subsetneq I_b'$ 或 $I_b' \subsetneq I_a'$：通过一次 Thompson-$F$ 二进分裂算子精确消解部分重叠。

### 2.2 一号负向发现：急切记账的“指数墙” `[证伪]`

很自然的工程直觉是：既然每条边代表一个分段仿射的二进区间映射（从左端点到右端点），那我们在每次交互时**急切（eager）地把两条相邻边复合为一个规范化的分段线性（PL）表 / 边词 / 共享森林 DAG（即使加上 RLE 游程压缩与全局 Hash-Consing）**，不就行了吗？

**我们在研究中无条件证伪了这一整类思路**：
- 我们构造了结构极其简洁的纯 λ-项族 **`dist_k`**（仅需线性原生交互步 $u = 67k + 251$，且不包含任何死代码或冗余擦除）。
- 即使开启经典的 `t-safe` 安全折叠与 BOHM Branch B 合并，`dist_k` 依然会在单条活跃边上产生 **$12 \cdot 3^k = 2^{\Omega(u)}$ 个活跃、不安全、语义可观测的分段断点**（构成三进制 Cantor 阶梯；$k = 12$ 时 $u$ 仅 $1{,}087$ 步，断点已达 **637.7 万个**，见后文 **Figure 3B**）。
- 类似地，我们对 `LS_btree(n)`、`zig4(n)` 以及交替周期-2 比特流 `G_L`（长度 $\Theta(2^L)$ 的 `010101...`）的实测证明：任何急切展平边词或无压缩展开比特栈的方案，都会在线性步内撞上指数墙。

> [!IMPORTANT]
> **核心架构转折点**：不要试图在每次连线时把边上的历史映射“算平”（eager）。相反，应当用 $O(1)$ 的不可变共享 DAG 把复合历史**懒惰地（lazy）留成一棵绳树（Rope）**，只在真正需要判定两个扇的区间关系时，才把单个查询区间**按需穿过**这棵绳树并辅以热带剪枝与局部记忆化！

---

## 3. 组合子系统：极化 10-Tag S8S10 与纯 Lafont 降维

为了同时兼顾**完整 UTLC 强 β-规约**（含 `Y`-组合子与死分支发散项，如 `K I Ω`）以及**精确的交互网形式化**，我们以极化 10-tag 交互网 **S8S10** 作为底层组合子系统。

### 3.1 10 个核心极化标签（严格 5 正 5 负二分）

交互网中每条合法连线都连接一个**正端口（`POS`）**和一个**负端口（`NEG`）**，因此每对主动对必为 `POS >< NEG`（共 $5 \times 5 = 25$ 组完备规则）：

| 功能域 | 正标签 (`POS` 主端口) | 辅端口极性 | 负标签 (`NEG` 主端口) | 辅端口极性 | 语义角色 |
| :--- | :--- | :---: | :--- | :---: | :--- |
| **λ 演算** | `lam` | `(POS, NEG)` | `app` | `(NEG, POS)` | 抽象与已强求应用（`lam >< app` 触发 β-归约） |
| **最优共享** | `dupPos` | `(NEG, NEG)` | `dupNeg` | `(POS, POS)` | 正向扇出与负向扇入（携带二进区间 `iv` 与源编号 `orig_id`） |
| **显式擦除** | `eraPos` | `()` | `eraNeg` | `()` | 零元擦除子（层透明，局部回收死子网） |
| **需求控制** | `lapp` | `(NEG, NEG)` | `frc` | `(POS,)` | 惰性应用门控与 WHNF 强求信号（防止提前展开 `Ω` 等死实参） |
| **强范式透传** | `nfrcPos` | `(NEG,)` | `nfrcNeg` | `(POS,)` | 穿透 `lam` 体与实参，驱动强 β-范式收敛 |

- **翻译（λ-项 → S8S10）**：自由/绑定变量的多次出现由 `dupNeg` 树扇入、零次出现由 `eraPos` 封口；所有应用初始编码为惰性门控 `lapp`（强规约顶层接入 `nfrcNeg`，弱头范式接入 `frc`）。
- **为什么 10-tag 需求控制不可替代 `[实测]`**：在 `strong-reduction-tests` 中存在大量含 `Y`-组合子的递归程序。缺少 `lapp` 门控的 6-tag 系统即使在根驱动按需调度下，也会因穿透 `dupPos` 暴露死递归分支而在 **501 / 1,197** 项上超时发散；而 10-tag `lapp`/`frc`/`nfrc±` 配合上下文引导回读驱动调度（`DemandWalk`）使全部 2,926 项测试保持 **0 失败**。

### 3.2 两种语义严格等价的物理形态

为了让形式化理论（要求零边标签的标准 Lafont 交互网）与高性能运行时（要求低延迟、短关键路径）无缝统一，我们的系统具备**双形态精确对应**：

```mermaid
flowchart LR
    subgraph L["形态 A：纯 Lafont 无标签边模型 BipolarAF (Cell R M)"]
        direction LR
        C1["Core Cell (如 dupPos)\n辅端口自带局部 Rope 累积器"] --- M1["显式一元节点 M±\n仅 1 主端口 + 1 辅端口\n势能 w_pure=4 / w_two=6"]
        M1 --- C2["Core Cell (如 dupNeg)\n边上完全零标签!"]
    end

    subgraph E["形态 B：边标签主动对融合执行版 (Proto 6.1 / Rust)"]
        direction LR
        E1["Proto61Cell (dupPos)"] ---|"内联 24 B Rope 句柄\n零静默管理步"| E2["Proto61Cell (dupNeg)"]
    end

    L <==>|"吸收融合等价\nLean 4 机证 T_silent <= 14u"| E
```

- **纯 Lafont 降维版 `BipolarAF`**：完全符合 Yves Lafont 1990 原始定义（边上零标签、仅主对主交互）。所有压缩 BK 算子都由显式一元节点 `M±[fwd, bwd]` 承载。我们已在 Lean 4.24.0 中**无条件机证**其吸收融合势能证书 `(w_pure = 4, w_two = 6, rate = 21)` `[机证]`：无论采取何种规约调度，全网物理静默步数严格满足
  $$T_{\text{silent}} \le 14u \quad (\text{全惰性 } \texttt{allLAPP} \text{ 模式下 } \le 8u),$$
  而在真实 `strong-reduction-tests` 最难 50 项（累计 170.9 万步）中，实测静默/原生步比低至 **`0.506`**（`0` 次证书违例）。
- **主动对融合执行版 `Proto 6.1` / Rust `s8s10_bk_rs`**：直接将 `M±` 内联到端口/边上的 24 字节 `Rope` 句柄中，消除静默步并将并行关键路径长度缩短 **`2.7×–4.6×`**。

---

## 4. 核心设计：三层零全局表 BK 架构（Prototype 6.1）

整体架构如 **Figure 2** 所示，遵循一条铁律：**全栈零全局哈希表、零全局锁、引用计数严格无环 GC**。

![Figure 2. Unified Three-Layer Zero-Global S8S10 Runtime Architecture](./figures/fig2_proto61_architecture.png)

### 4.1 Layer 0：静态 `orig_id` 零 BK 快启动（Theorem D1 `[已证]`）

PL 学者最关心的问题之一是：**“对于简单的一阶/线性/EAL 程序，最优规约的 BK 是否会带来不必要的常数税？”**

我们证明了 **Theorem D1**：在任意合法调度下，全网发生的第一次扇交换（`dup_comm`）**绝不可能**出现在两个拥有相同静态编译期源编号 `orig_id` 的扇之间。
- 因此，只要运行期间尚未遇到 `orig(a) != orig(b)`，Layer 0 引擎就在仅 **32 字节（半条 L1 缓存行）** 的极简单元 `Layer0Cell` 上以**零 Rope、零 ShiftOp、零 Bit-SLP** 直跑——不仅覆盖整个 EAL 片段，还覆盖严格更大的 `dup_comm == 0` 片段（甚至包含 $\mathsf{P}$-完全的布尔电路求值问题 `BarrA5_4WireCVP`！）。
- 一旦遇到首个跨源扇碰撞 `orig(a) != orig(b)`，自证无缝切换至 Layer 1（实测切换总开销仅 `+0.8% ~ +5.4%`）。
- 实测效果：在 `strong-reduction-tests` 中，**97.9% 的 EAL 测试（521/532）** 与 **56.3% 的全量真实程序（674/1,197）** 全程在 Layer 0 零 BK 完成！

### 4.2 Layer 1：懒惰 4-Kind 二进热带绳 `GCSafeRope`

进入一般 UTLC（`dup_comm > 0`）后，边上挂载不可变共享的 4-kind 绳树 `GCSafeRope`（核心仅 395 行代码）：
1. **`Id`**：恒等映射；
2. **`Shift(m, delta, lo, all_safe, dir)`**：单个基本 Thompson-$F$ / 层偏移算子（Rust 中以 16 字节 `Copy` 类型 `InlineShift` 内联在枚举里，单偏移边**零堆分配**）；
3. **`Cat(left, right)`**：复合两个映射的不可变 DAG 节点，携带 **3 整数热带包围盒（Tropical Bounding Box） `(lo, ts, sh)`**（其中 `lo` 是该子树可能触及的最小整数槽位）与展开长度 `unf`；
4. **`Rev(child)`**：语义求逆节点，借助**弱引用 `_rev_ref`（Rust `Weak<GCSafeRope>`）** 做到：
   - 对任意庞大子绳 `R`，`R · rev(R) → Id` 在 $O(1)$ 内镜像抵消；
   - **彻底打破引用环**，丢弃网络后 `Arc` 引用计数立即 100% 归零回收（0 内存泄漏）。

#### 极化快路径与 Lean 4 抓出的三处隐蔽守卫
当两条极化边（仅含可压缩方向）拼接时，算法先走极化快路径：`t-safe`（$m \ge 1$ 延迟折叠）+ BOHM Branch B 合并 + 异向对撞交换。一旦碰到不安全组合，**绝不急切展开**，立即封装为懒惰 `Cat`（`POL_MIX`），并使用 **DAG-Safe AVL**（仅当线性链满足 `unf <= 4 * depth` 时才旋转，避免像朴素 AVL 那样拆散共享平方 DAG 而变慢 `15.4×`）。

> [!TIP]
> **形式化反哺工程的经典案例**：在将极化快路径机械化为 Lean 4.24.0 证明时，Lean 连续抓出了 **3 处人工测试极难发现的缺失守卫**——2 处 BOHM Branch B 边界（`lo_up <= m + 1 + i`、`lo_lo <= n + 1`）与 1 处非紧负偏移对撞边界（`op1.lo <= op2.lo + op1.delta`）。特别是后者的对称反例 `CE4b`（`(6,+1,6,>) + (5,-2,5,<) @ (4,[])`）在未加守卫时**不会抛任何异常，而是静默将合法结果 `(4, '')` 破坏为 `(4, '0')`**！如今这 3 处守卫已 100% 机证并对齐至全部 Python 与 Rust 引擎。

#### 懒惰重路径求值：`eval_interval` 与两级局部缓存
当 `dupPos >< dupNeg` 需要把二进区间 `(slot, bits)` 穿过 `POL_MIX` 的 `Cat` DAG 时，执行如下按需压缩求值流程：

```mermaid
flowchart TD
    Q["输入查询: eval_interval(node, rev, slot, bits)"]
    B{"热带包围盒剪枝:\nslot < node.lo ?"}
    SKIP["O(1) 跳过整棵子树!\n直接返回 (slot, bits)"]
    K{"node.kind ?"}
    SH["Shift 节点:\nO(1) 更新 slot 与 AVL BitNode"]
    C1{"Tier-1 每 Cat 内联缓存:\n命中 K=8 无锁环形 FIFO ?"}
    HIT["纯只读命中! 零堆分配\n直接替换前缀 pop -> push 并返回"]
    C2{"工作集 > 8 溢出?\n查 Tier-2 私有 Z-Node Patricia Trie"}
    EVAL["未命中: 递归先穿 A 再穿 B\n汇总精确 (pop, push, s_out)"]
    WR["无锁/局部写回缓存\n(Lean Module 10 机证良性竞态幂等)"]

    Q --> B
    B -->|"是"| SKIP
    B -->|"否"| K
    K -->|"Shift"| SH
    K -->|"Cat"| C1
    C1 -->|"命中 (99.5%+ 节点全内联)"| HIT
    C1 -->|"未命中"| C2
    C2 -->|"命中 Z-Node"| HIT
    C2 -->|"未命中"| EVAL
    EVAL --> WR
    WR --> HIT
```

其中两项数据结构设计尤为关键：
- **`64 B` 不可变 AVL `BitNode`（恰好 1 条 L1 缓存行）**：用平衡直线程序（SLP）表示二进比特串，单次拼接仅 $O(1)$，支持高达 **1,500 亿比特** 的超长串而不退化；内置 $O(1)$ `lead_zeros` / `trail_zeros` 与双 Karp-Rabin 哈希（对极端百亿比特错位判等还可选接确定性 Jeż 局部一致重压缩 Tier-2，零哈希 $O(1)$ 指针判等，实测提速 `7.25×`）。
- **两级每 `Cat` 节点局部缓存（15C + 16B 跨路发现）**：默认仅用节点内联的 **定宽 `K = 8` 槽无锁环形 FIFO**（命中纯只读、零动态 Trie 分配，在 `strong-reduction-tests` 中覆盖 `99.5%+` 节点且 SIMD 吞吐反超无界 Trie 4.9%）；仅对极少数工作集超过 8 的热 `Cat` 节点懒惰升级为每节点私有的 **`lead_zeros` 索引 Z-Node Patricia Trie**，既彻底消除定宽驱逐抖动（将 `#743` 从 5s 超时压至 `599 ms`），又把病态 `0^j 1` 一元 Trie 深度压至 $O(1)$！

### 4.3 Layer 2：可开关的局部镜像 `Safe-η`

在 S8S10 原规则下，某些项（如 `unsafe_LS_btree_v1`、`evo_cubic_chain`）会因残留 `(lam, app)` η-红式反复裹挟 `DUP+` 导致二次甚至三次开销。Layer 2 在局部检测到 `(lam, app)` 辅端口形成 2 边 η-结构且两翼 Rope 满足零全局表镜像等价条件时，直接就地消去：
- **关闭（默认）**：严格保 α-精确 β-NF；
- **开启**：严格保 βη-NF，将 `unsafe_LS_btree_v1(32)` 从 $O(u^2)$ 压回线性 $O(u)$（`BipolarAF` 提速 **`29.05×`**），将 `evo_cubic_chain(48/64)` 从 $O(u^3)$ 压回线性 $O(u)$（Rust 仅 **`1.95 ms`**），且对非 η 杀手项 `0%` 退化。

### 4.4 发散探索收获：Pure-$F^+$ 10-Tag `LS10` 极简备选路线

受 Lambdascope 启发，我们还并行探索并机证了一条更极简的代数路线 **Pure-$F^+$ `LS10`**（`16C report.md`）：采用补码二进点模型 $\Psi(s, \text{stk}\cdot 1^\infty) \in (s, s+1]$，让每个 `bshift` 都成为**无异常全双射**——**零 croissant、零 Branch B、零非紧对撞边界**，关键守卫直接减半（`6` 条 vs AG98 `12` 条），且 7 条需求控制规则中有 6 条零 Shift / 零 Eval 透明执行。
- 实测对决结论极为有趣：在 34 项合成对抗杀手上，AG98 `Proto 6.1` 凭借 $m \ge 1$ `t-safe` 仍以 `17–13–4` 胜出；但在 200 项真实 `strong-reduction-tests` 分层抽样中，**`LS10` 以 `32–6`（总开销少 `1.59×`，最难 30/30 全胜）反转胜出**。其零求值透明需求控制布线可直接移植回主线 `Proto 6.1`，实现双赢。

---

## 5. 工程实现与实证：原生 Rust 引擎与真实世界检验

我们在 **Rust 1.97.0**（`x86_64-pc-windows-msvc`，**0 外部 crate 依赖**、0 编译警告）中完整落地了三层架构 `s8s10_bk_rs`，并在权威开源强 β-规约基准库 `marvinborner/strong-reduction-tests`（按其 README 严格的 **5 秒单测超时协议**）与我们全部 Sprint 10–15 对抗杀手项上进行了真机实测（见 **Figure 3**）：

![Figure 3. Empirical Validation: strong-reduction-tests Scoreboard, Eager Exponential Wall, and Theory Chasm](./figures/fig3_benchmarks_and_theory_chasm.png)

### 5.1 关键实测数据一览 `[实测]`

1. **`strong-reduction-tests`（全量 2,926 项 BLC 测试，0 失败、0 错误、0 内存泄漏）**：
   - **`tests`（1,197 项真实 `bruijn` 程序）**：Rust `Proto 6.1` 单线程拿下 **`1,195 过 / 2 超时 / 0 失败`**（100% 精确 α-NF，总耗时 `39.37 s`，中位数 **`42.6 µs`**），远超 HVM4（`1122/7/69 错`）、HVM3（`1122/73/2 错`）、Rebound（`1104/93/0`）、Freya（`1095/15/87 错`）与 HVM1（`930/266/1 错`），仅差 1 项追平 Optiscope（`1196/1/0`）——且其中 `#874` 在 `DemandPrio` 调度下 `4.87 s` 已过，实际仅剩 Optiscope 同款自解释元测试超时 `#885`。即便纯 Python 参考实现也跑出 `1,065 / 1,197`（0 失败），反超编译版 HVM1！
   - **`tests_eal`（532 项 EAL 测试）**：**`532 / 532` 全通**，总耗时 **`15.49 ms`**（预热 `6.95 ms`，中位数 **`9.3 µs`**），**97.9%（521/532）** 零 BK 直通。
   - **`uni.blc` 1 层自解释器塔（1,197 项，4 线程）**：**`747 过 / 450 超时 / 0 失败`**（累计执行 **18.0 亿次** 原生交互，结束后 `live_ropes = 0, live_bits = 0`），碾压 Freya（`90 / 209 / 898 错`）。
2. **对抗杀手项与硬件级吞吐**：
   - 急切杀手 `dist_12`：`2.61 ms`；`LS_btree(16)`：`4.78 ms`；`G_15` 100k：`595 ms`；
   - 自复制平方杀手 `evo_1034` 200k：**`1,058 ms`（`5,292 ns/u`，保持 $O(u \log u)$，`K=8` 比 `K=16` 快 17%）**；
   - $\mathsf{P}$-完全电路 `BarrA5_4WireCVP(10)`：Layer-0 **`2.92 ms`（`286 ns/u`，提速 `16.3×`）**；
   - 三次退化族 `evo_cubic_chain(64) + Safe-η`：**`1.95 ms`（`1,050 ns/u`，提速 `8.30×`）**。
3. **真实多核扩展与并发幂等**：
   - 无任何全局锁，8 线程跑 4,788 项真实规约实测加速 **`4.96×`（`2.90M commits/s`）**，重度 Layer-1 `evo_1034_50k` 达 **`2.74×`**；
   - 在严格 BSP/PRAM 并行仿真中，`G_15` 达 **`123.5×`** 真实并行 BK 加速，`5,046 / 5,046` 次并发同键 CAS 写竞态 **100% 比特级幂等**，1-bit 双队列（Fast/Heavy）可将 32-lane GPU warp 分化压至 `0.0%`。

---

## 6. 形式化验证与复杂性理论全景（含诚实边界声明）

对于 PL 学者而言，工程跑分之外更重要的是：**究竟有哪些性质已经机械化证明？哪些已被证伪？完整 UTLC 的无条件最坏复杂性界还差哪最后一步？**

```mermaid
flowchart TD
    subgraph VER["已闭合的机械化证明与无条件定理"]
        V1["轴 1：物理交互步线性\nBipolarAF (4,6,21) 证书\nT_silent <= 14u [Lean 4 机证]"]
        V2["内核正确性与并发幂等\n4-Kind GCSafeRope + Branch B + 14C 守卫\nPure-F+ 全双射 + K 槽并发缓存 [Lean 4 机证]"]
        V3["片段线性性\nTheorem D1: dup_comm == 0 严格 O(n+u)\n含 EAL 与 P-完全电路 [已证]"]
        V4["复杂性精确归约\nTheorem E1 (消除 Way-1 扇入) [Lean 4 机证]\nTheorem D2 & E2 (Trie 上界) [Lean 4 机证]"]
        V5["博弈语义与骨架收紧\nTheorem F1-F4: HO/PAM 精确同构\nF2_bound 压缩分叉骨架交替上界 [已证]"]
    end

    OPEN["唯一残留开放猜想 (Conjecture D3-B) [开放]\n所有 λ-可达冷对局的压缩分叉骨架交替数\n满足 F2_bound = O(1) 或 2^F2_bound <= poly(n+u)"]

    GOAL["终极定理：完整 UTLC 无条件 PolyRAM\n对任意闭 λ-项，总 RAM 记账开销 = poly(n + u)"]

    V1 --> GOAL
    V2 --> GOAL
    V3 --> GOAL
    V4 --> V5
    V5 --> OPEN
    OPEN ==> GOAL
```

### 6.1 10 模块 Lean 4.24.0 机证库（10,528 行 / 371 条定理，`[机证]`）
全部 10 个模块零 `Mathlib` 依赖、一键联编 **0 错误、0 警告、0 `sorry`、0 自定义公理**（`92/92` 核心定理 `#print axioms` 审计洁净，详见 `16E report.md`）：
- 模块 1–7（6,804 行 / 199 定理）：森林 DAG 次可加性、懒惰二进热带代数、`t-safe` & BOHM Branch B 健全性、10-tag `BipolarAF` `(4,6,21)` 静默步证书、`Proto 5.2` 混合健全性、统一 4-kind `GCSafeRope` 与 14C 非紧对撞守卫、以及接入上游 `S8S10.PrefixCostCertificate` 的 RAM 成本证书。
- 模块 8–10（3,724 行 / 172 定理）：**`PatriciaBitAltRank.lean`**（Theorems D2/E1/E2 含紧致性构造）、**`LambdascopeFPlusSoundness.lean`**（Pure-$F^+$ 补码全双射与 Universal `beta` Dichotomy）、**`FixedCacheIdempotency.lean`**（`K`-槽无锁环形 FIFO 命中只读与良性竞态幂等合流）。

### 6.2 对完整 UTLC 复杂性边界的精确刻画（以及唯一尚未闭合的引理）
在一般 Thompson-$F$ 直线程序上，存在非 λ 可达的 QBF 构造（BFLW 2022），单次求值就能造出 $\Theta(2^n)$ 片 Trie 叶子（`cold_B_rank = n+2 = 9`，`F2_bound = 10`）。这说明完整 UTLC 的 `PolyRAM` **本质上是一个 λ-可达性定理，而非纯群论定理**。通过 Sprint 14–16 的理论推进，我们已把整个开放问题压榨到前所未有的窄口：
1. **Theorem E1 `[机证]`（彻底消除外部扇入 Way-1）**：$P_{\text{global}} \le 2u \cdot K_{\text{cold}}$，因此外部多次查询永远不可能制造超多项式爆炸；完整 UTLC `PolyRAM` **严格等价于单次冷求值有界性 $K_{\text{cold}} = \mathrm{poly}(n+u)$**。
2. **Theorem F2 `[已证]`（压缩分叉骨架交替数紧上界）**：红队进化搜索曾找到单次冷求值含 `1,004,999` 次原始比特翻转的 λ-项（`evo16_10_SW0G0G0`），但它仍保持 `cold_B_rank = 1, K_cold = 3`——因为全部百万次翻转都折在单条无分支压缩边内。Theorem F2 仅对**真正引发分叉的决策骨架**计交替数，无条件证明 $B_{\text{rank}}(T) \le \mathrm{F2\_bound}(T)$，将上述反例上界瞬间收紧 **`1,004,999×`**（至精确 `1`）。
3. **Hyland–Ong 博弈语义 / Danos–Regnier PAM 精确同构（Theorems F1 & F4 `[已证]` + 6,015/6,015 零偏差实测）**：懒惰 `GCSafeRope` 求值与无 Rope 的 PAM 指数视图求值器**精确同构**；由于无罪（innocent）λ-策略满足**拷贝索引参数性**（`12,504/12,504` 次冷叶子双射等变实测零错，真实程序 `evo_1034` 上 `94.2%` 叶子满足 `pop == EMPTY`），单条边内部无法执行 BFLW 式的非无罪按位分支交换子开关。
4. **诚实的边界声明**：
   - **关于正确性**：Lean 4 已机证全部 BK 代数、Rope 语义、物理步证书、Trie 复杂性归约与并发缓存，但**完整的 10-tag 图重写机到 UTLC β-等价（readback soundness）的端到端连接**目前依赖 2,926 项真实 BLC 精确 α-NF 测试与数万轮多调度锁步验证，尚未在 Lean 内拼接为一个顶层大定理。
   - **关于终止性与调度**：底层 25 组规则严格强合流、调度无关；但对包含发散死子项的 UTLC（如 `Y`-组合子），获得完备强规范化终止性仍需上层按需调度器（如 `DemandWalk`）选择先规约哪对合法主动对。
   - **关于最坏 RAM 上界 `[开放]`**：全库 588 轮对抗 UTLC + 1,197 项真实 `strong-reduction-tests` 中，**`cold_B_rank ≤ 2`（真实程序全部 `0`–`1`）、`F2_bound ≤ 3`**（见 **Figure 3C**）；但将博弈语义无罪参数性转化为“所有 λ-可达冷对局满足 `F2_bound` 有界”的最后一步数学证明（Conjecture D3-B）目前仍是开放问题。

---

## 7. 复现与深度阅读索引

- **冻结参考实现与架构规范**：`proto61_s8s10.py`、`bipolar_af_proto61.py`、`RUST_DESIGN.md`
- **原生 Rust 1.97.0 引擎与 `strong-reduction-tests` 跑分**：`s8s10_bk_rs`、`16B report.md`、`16A report.md`
- **Pure-$F^+$ 10-Tag `LS10` 对决与 Jeż Tier-2**：`ls10_fused_proto.py`、`16C report.md`
- **复杂性理论（Theorems E1–E2, F1–F4）与博弈语义同构**：`15B report.md`、`15E report.md`、`16D report.md`
- **10 模块 Lean 4.24.0 机证包**：`lean_pkg/`、`16E report.md`
