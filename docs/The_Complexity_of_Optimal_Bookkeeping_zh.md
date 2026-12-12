# The Complexity of Optimal Bookkeeping: Algebraic Potentials, Deterministic Transport Certificates, and Homogeneous Interaction-Net Execution

**Abstract.** Optimal reduction in the untyped $\lambda$-calculus (UTLC), introduced by Lévy and realized on interaction nets by Lamping, collapses entire families of redexes into single $\beta$-steps at the price of local *bookkeeping* (BK) deciding whether colliding duplication fans annihilate or commute. While static type-and-size potential methods (notably Gimenez and Moser, POPL 2016) tightly bound sequential and parallel cost for weak, boxed interaction nets, the dynamic cost of local bookkeeping in *strong, box-free* optimal UTLC nets has remained elusive: eager bookkeeping schemes suffer exponential blowup $\Omega(2^{\Omega(u)})$ in the number $u$ of structural interactions, whereas pointer-free $O(1)$-word local states are unconditionally impossible.

We present a unified theoretical, algorithmic, and machine-checked framework (`Candidate 101` / `s8s10-cdd101`) for the complexity of optimal bookkeeping on the polarized 10-tag interaction net **S8S10**. First, we establish a four-layer cost model factoring structural work, physical manager absorption, Word-RAM operations, and parallel depth, proving exact sequential physical linearity ($T_{\mathrm{silent}} \le 14u$, and $\le 8u$ under lazy placement) via a componentwise-minimal `(4, 6, 21)` potential and decoupling Word-RAM cost from local branching rank via a four-component potential $\Psi$ and causal charging. Second, we combine Thompson's group $F$ total dyadic stream actions (`Pure-F+`), tropical bounding boxes, order-preserving `Pow` orbit jumps, persistent two-ended buffered catenable deques (`BufDeque`), and a deterministic zero-slicing coinductive **`Transport(L, X, Y, R)`** certificate kernel (`71` rules, checking cost $\le 8|D|$). In native zero-dependency Rust (`ls10_bk_rs_v35`), this collapses the hardest non-commuting squaring families (`SqAltF0F1(5)` at $2.76 \times 10^{21}$ bits and `Comm4_Sq(3)` at $2.87 \times 10^{47}$ bits) below $u^{1.3}$ ($\alpha = 1.21$–$1.28$, zero fallback, zero memory leaks) while solving `1,197/1,197` strong-reduction tests and `50/50` two-level `uni.blc` self-interpreter towers. Third, we realize bookkeeping itself as a strictly first-order, strongly normalizing Layer-1 interaction net (*IN for IN*), proving a strict hardware primitive separation `Model W3 ⊊ Pure Memo-Free Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2)`. Finally, we chart the reachability and communication-complexity boundaries—including the `S0→S3` observability–compression duality, the exact double phase transition across `STLC_k + fix` and Rank-2 System F, and a 2,029-program BLC information-theoretic audit—backed by a standalone 28-module, 31,602-line, 1,321-public-theorem Lean 4.24.0 formalization with zero `sorry`, zero custom axioms, and zero `native_decide`.

**Keywords:** Interaction Nets, Optimal $\lambda$-Reduction, Bookkeeping Complexity, Thompson's Group $F$, Potential Analysis, Persistent Catenable Deques, Proof Certificates, Formal Verification.

---

# 最优记账的复杂度：代数势能、确定性传输证书与同构交互网执行

**摘要.** 始于 Lévy 并在交互网上由 Lamping 实现的无类型 $\lambda$-演算（UTLC）最优规约，能够将同一红式家族合并为单次 $\beta$-交互，其代价是引入局部**记账（bookkeeping, BK）**以在复制扇相撞时裁决湮灭或交换。以 Gimenez 与 Moser（POPL 2016）为代表的静态尺寸与势能分析已为弱规约、带盒（boxed）交互网建立了紧致的串行与并行复杂度刻画；然而，在**强规约、无盒（box-free）**的完整 UTLC 最优交互网上，局部记账的动态复杂度长期处于混沌之中：急切记账方案在结构交互步数 $u$ 上遭遇无条件指数爆炸 $\Omega(2^{\Omega(u)})$，而无指针常数位宽局部状态则在信息论上严格不可能。

本文系统呈现我们在极化 10 标签交互网 **S8S10** 上围绕最优记账复杂度建立的统一理论、算法与机械化验证体系（项目代号 `Candidate 101` / `s8s10-cdd101`）。首先，我们建立从语义共享到并行深度的四层复杂度模型，通过最小势能证书 `(4, 6, 21)` 机证纯 Lafont 物理交互步的严格线性上界（$T_{\mathrm{silent}} \le 14u$，全惰性放置下 $\le 8u$），并借助四分量 Word-RAM 势能 $\Psi$ 与因果记账定理将总开销与局部最坏分支秩解耦。其次，我们将 Thompson 群 $F$ 全双射二进流作用（`Pure-F+`）、热带包围盒、保序 `Pow` 轨道跳跃、双端缓冲持久化可连接双端队列（`BufDeque`）与零切片共归纳 **`Transport(L, X, Y, R)`** 证书内核（71 条规则，校验成本 $\le 8|D|$）融合于零外部依赖的原生 Rust 引擎 `ls10_bk_rs_v35`，在 $2.76\times 10^{21}$ bit 的 `SqAltF0F1(5)` 与 $2.87\times 10^{47}$ bit 的 `Comm4_Sq(3)` 上以零回退、零泄漏将标度指数压至 $\alpha = 1.21$–$1.28$，同时在真实 `strong-reduction-tests`（`1,197/1,197`）与两层 `uni.blc` 自解释器塔（`50/50`）上取得全量通过。再次，我们构建了无需第三层元记账的两层同构交互网原机（“IN for IN”），确立精确的硬件原语分离链 `Model W3 ⊊ 纯无 Memo Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2)`。最后，我们精确刻画了 `S0→S3` 可观察性–压缩对偶、跨越 `STLC_k + fix` 至 Rank-2 System F 的双重相变、$\Lambda_{\le 2}$ 在 `allLAPP` 与 `allAPP` 下的分岔以及通信与表示无关下界，并由一套 28 模块、31,602 行、1,321 条公开定理（总计 1,429 条）的零 `sorry`、零自定义公理、零 `native_decide` Lean 4.24.0 形式化库提供可信支撑。

**关键词：** 交互网；最优 $\lambda$-规约；记账复杂度；Thompson 群 $F$；势能分析；持久化双端队列；传输证书；机械化验证。

> **证据纪律说明.** 为保证理论边界与实证结论的严格可追溯性，全文对每一核心命题均标注其精确证据状态：`[机证]` 表示已由 Lean 4.24.0 机械化证明（零 `sorry`、零自定义公理、零 `native_decide`）；`[已证]` 表示严格数学定理或结构障碍；`[实测]` 表示在零语义失配与零内存泄漏核验下可复现的实证测量；`[证伪]` 表示经显式反例无条件否定的命题；`[开放]` 表示精确收束且尚待证明的理论前沿。

---

## 1. 引言

设想给定一个闭无类型 $\lambda$-项 $M$，它在一台配备理想预言机（oracle）的交互网上，经由 $u$ 次原生结构交互（$\beta$-归约、扇湮灭、扇交换与擦除）终止于强范式。所谓“理想预言机”，是指每当一个正向复制扇 `dup+` 与一个负向汇聚扇 `dup-` 主端口迎面相撞时，预言机都在单位时间内准确告知网络：这两个扇源于同一次共享复制（应当**湮灭**合并），还是源于两次独立复制（应当**交换**穿透）。现在提出一个看似初等却困扰了最优规约研究三十余年的问题：

> **若撤去全局预言机，仅凭严格局部、调度无关的记账信息在运行期自主裁决每一次 `dup+ ⋈ dup-` 碰撞，整个规约过程的真实计算代价是多少？**

直觉常常诱使我们给出一个过于简单的答案——要么乐观地以为每次碰撞只需比较一对整数层号、付出 $O(u)$ 的常数税，要么悲观地认为在无类型 $\lambda$-演算的高阶自应用面前，记账必然像历史上的显式括号系统那样退化为指数代价。**真实的答案是：单看 $u$ 本身并不能决定记账复杂度；它实质上由底层计算模型所允许的共享与记忆化原语严格分层决定。** 下面三种截然不同的复杂度机制直观地勾勒出这一现象：

| 局部记账执行机制 | 代表架构与原语 | 典型项与 `EAL` / `Omega` 代价 | 共享高阶 DAG / 极端对抗项代价 | 证据状态 |
| :--- | :--- | :--- | :--- | :---: |
| **机制 I：急切 / 一元记账** | BOHM、显式 PL 表、$\Delta K$-Nets | `tests_eal` 仍付 `67.8%` 一元步 | `dist_k` 上无条件 $\Omega(2^{\Omega(u)})$（$12\cdot 3^k$ 断点） | `[已证]`+`[实测]` |
| **机制 II：纯无 Memo Lafont + `NUM`** | 局部二元交互网 + Thompson 前向移位 | `tests_eal` $O(u)$，`Omega(50k)` $O(1)$ 空间 | 不同输入穿共享 DAG 必然撞墙 $\Theta(2^d)$ | `[已证]`+`[实测]` |
| **机制 III：压缩 `Pure-F+` / `Transport` + Actor-Memo** | `ls10_bk_rs_v35`、融合 `IN4IN` (`Model W2`) | `tests_eal` 100% 零 BK，`Omega` `4–20` 活格 | 实测 $O(u \log^c u)$（$\alpha = 1.21$–$1.28$ 至 $2.87\times 10^{47}$ bit） | `[实测]`+`[机证]` |

这一三分格局揭示了最优记账复杂度的核心张力。早期的 Lamping 算法与 Asperti–Guerrini 括号系统将记账编译为大量显式一元括号（croissant/bracket），在极短的纯 $\lambda$-项上即可迫使记账步数相对于 $u$ 指数膨胀；即便转向分段线性表或哈希驻留森林 DAG，任何在连线时**急切展平（eager normalization）**的方案都会在仅需 $u = 67k+251$ 步的纯 $\lambda$-项族 `dist_k` 上遭遇 $12 \cdot 3^k$ 个语义可观测断点。反之，如果彻底禁止指针与局部记忆化（仅允许每个节点持有 $O(1)$ 机器字的局部状态，即 `Model W3`），信息论鸽巢下界又无条件地排除了其对 `Pure-F+` 网的可实现性。

在方法论上，本文深受 Gimenez 与 Moser（POPL 2016）关于交互网复杂度的工作启发。他们通过引入与数据类型、尺寸和调度相耦合的势能函数，为**弱规约、带显式盒（boxed）**的交互网建立了统一的串行步数与并行深度刻画，并在其文末 §9 明确指出：将复杂度分析推进至*“非弱（强）规约、最优串行规约以及并行规约”*是核心未竟方向。本文正是沿着这一轨迹，针对**强规约、无盒、完整 UTLC**的最优交互网，以动态代数势能、确定性证明证书与两层同构交互网执行回答上述核心问题。

**全文路线图.** 第 2 节回顾 Lafont 交互网、极化 10 标签系统 **S8S10** 及其四层复杂度模型，并通过 `dist_k` 确立急切记账的指数障碍。第 3 节给出 `Pure-F+` 全双射二进流语义与 `BipolarAF` 吸收融合机，证明串行物理步线性定理（定理 1，$T_{\mathrm{silent}} \le 14u$）以及四分量 Word-RAM 势能与有效分支定理（定理 2）。第 4 节构造 2 状态 3 栈符号 DPDA、热带包围盒、保序 `Pow` 轨道跳跃与双端缓冲持久化双端队列 `BufDeque`，并建立 71 条规则的零切片 **`Transport(L, X, Y, R)`** 证书内核及其线性校验定理（定理 3），辅以 $2^{60}$ 次共轭幂与中插平方族的完整算例。第 5 节转向并行与硬件同构执行，提出两层 S8S10-IN4IN 架构（无第三层元记账），证明精确的硬件原语分离定理（定理 4）与 `Omega` 阶梯坍缩。第 6 节汇报跨越真实 BLC 基准、经典对抗杀手、Mechanism B 超长比特族以及 2,029 项 BLC 信息论审计的系统实证评估。第 7 节刻画 `S0→S3` 可达性对偶、双重相变、$\Lambda_{\le 2}$ 放置分岔、`PolySatBK` 饱和系统、通信与表示无关下界，以及 28 模块 Lean 4.24.0 机证库。第 8 节对比相关工作，第 9 节精确界定剩余的开放问题。

---

## 2. 交互网、极化 S8S10 与四层复杂度模型

我们首先给出极化交互网的形式化定义，确立 10 标签系统 **S8S10** 的主动对改写规则，并引入贯通全文的四层复杂度分解模型。

### 2.1 极化交互网与 10 标签 S8S10

**定义 1（极化交互网）.** 一个极化交互网签名由有限符号集 $\Sigma$、元数函数 $\mathrm{ar} : \Sigma \to \mathbb{N}$ 以及极性标注 $\mathrm{pol}_0(\alpha) \in \{+, -\}$（主端口）和 $\mathrm{pol}_i(\alpha) \in \{+, -\}$（$1 \le i \le \mathrm{ar}(\alpha)$，辅端口）组成。交互网 $G = (V, E, \partial G)$ 是节点集 $V$（每个节点标以 $\alpha \in \Sigma$）上端口之间的无向匹配，要求每条内部连线恰连接一个正端口（`+`）与一个负端口（`-`）。若一条内部连线连接两个节点的主端口，则称该节点对为**主动对（active pair）**，记作 $\alpha \bowtie \beta$。交互规则严格局限于主动对的替换，且保持外部自由接口 $\partial G$ 不变，因而天然满足一步强合流性（one-step strong confluence）。

在无类型 $\lambda$-演算的强 $\beta$-规约中，传统的 6 标签交互网（仅含 `lam`, `app`, `dup±`, `era±`）缺乏对惰性实参的门控能力：当 `dup+` 穿透尚未被需求驱动的 `Y`-组合子分支时，死代码中的发散红式会被提前激活（实测导致 `strong-reduction-tests` 中 `501 / 1,197` 项超时发散）。为此，我们采用严格 5 正 5 负二分的 10 标签极化交互网 **S8S10**。

**定义 2（极化 S8S10 签名与主动对规则）.** S8S10 的符号集划分为 5 个正主端口标签与 5 个负主端口标签，其辅端口极性按物理槽位顺序给出如下：

| 语义功能域 | 正主端口标签 (`+`) | 辅端口极性 | 负主端口标签 (`-`) | 辅端口极性 | 核心作用 |
| :--- | :--- | :---: | :--- | :---: | :--- |
| $\lambda$-抽象与应用 | `lam` | `(+, -)` | `app` | `(-, +)` | 函数体与绑定变量；已强求应用（触发 $\beta$） |
| 最优共享扇 | `dupPos` | `(-, -)` | `dupNeg` | `(+, +)` | 正向扇出与负向扇入（携带二进点状态） |
| 显式擦除子 | `eraPos` | `()` | `eraNeg` | `()` | 零元局部垃圾回收（层透明） |
| 惰性需求门控 | `lapp` | `(-, -)` | `frc` | `(+)` | 阻断未需求实参；WHNF 强求旋转 `lapp → app` |
| 强范式透传 | `nfrcPos` | `(-)` | `nfrcNeg` | `(+)` | 穿透 `lam` 体与实参，驱动强 $\beta$-范式收敛 |

共有 $5 \times 5 = 25$ 类极化主动对（其中 `dupPos ⋈ dupNeg` 按裁决结果细分为湮灭 `ANN` 与交换 `COMM`，合共 26 类原生提交规则族 `C1–C26`）。图 1 展示了 S8S10 中四类最关键的交互模式：
- **图 1(a) $\beta$-规约（`lam ⋈ app`）**：不遍历函数体子图，仅在 $O(1)$ 内将边上记账算子拼接至 `body↔ret` 与 `arg↔var` 两条连线；
- **图 1(b) 扇碰撞裁决（`dupPos ⋈ dupNeg`）**：全网唯一消费记账信息做拓扑分支的路口——将正向扇状态 $p_a$ 推过连线映射 $w_{ab}$，若 $w_{ab}(p_a) = p_b$ 则执行零新节点湮灭（`ANN`），否则裂变为 $2 \times 2$ 交换网格（`COMM`）；
- **图 1(c) 规范不变单侧穿越（`lam ⋈ dupNeg`）**：遵循 *Always-Move-Dup* 原则，仅对 `dupNeg` 执行单次逆求值 $p' = w_{\mathrm{mix}}^{-1}(p)$，内部 4 条交叉连线全为恒等映射 `Id`，外部两条连线以 $O(1)$ 共享原绳 $w_{\mathrm{mix}}$；
- **图 1(d) 纯 Lafont 降维（`BipolarAF`）**：将边上记账句柄还原为无标签边上的显式一元管理者节点 $M_{\mathrm{pure}}, M_{\mathrm{two}}$，在保持标准 Lafont 语义的同时实现严格线性静默步吸收。

![图 1. 极化 S8S10 核心主动对改写规则与纯 Lafont 吸收融合降维](figures/fig1_s8s10_rules.png)

### 2.2 急切记账的指数障碍

在进入懒惰代数记账之前，有必要说明为何任何试图在连线时将边上映射“算平”的急切策略皆不可行。

**例 1（`dist_k` 与急切断点爆炸 `[已证]` + `[实测]`）.** 考虑闭 $\lambda$-项族 $\mathtt{dist}_k$，其不含死代码与冗余擦除，在最优交互网上仅需严格线性数量的原生结构步 $u(\mathtt{dist}_k) = 67k + 251$。然而，在每一层递归中，非阿贝尔复制移位与 $\beta$-作用域释放反复交错，使单条活跃边上承载的分段仿射映射积累出 $12 \cdot 3^k = 2^{\Omega(u)}$ 个活跃、不安全且语义可观测的分段断点（几何上构成三进制 Cantor 阶梯；当 $k = 12$ 时，$u = 1{,}087$ 步即产生 $6{,}377{,}292$ 个断点）。因此，任何在每次交互中急切规范化分段线性表、边词或哈希驻留森林 DAG 的方案——即使启用经典 `t-safe` 折叠与 BOHM Branch B 合并——都在 $u$ 上遭遇无条件指数下界 $\Omega(2^{\Omega(u)})$。

### 2.3 四层复杂度分解模型

与 Gimenez 与 Moser（POPL 2016）区分抽象步数、串行步数与并行深度相呼应，我们将完整 UTLC 最优规约的复杂度分解为如图 2(a) 所示的四层传递链：

**定义 3（四层成本模型）.** 对任意闭 $\lambda$-项 $M$（初始网规模 $n = |G_0|$）及任一合法规约轨迹 $\tau$：
1. **语义共享层 $(n, f)$**：其中 $f$ 为 Lévy 红式家族数（$\beta$-交互数 $u_\beta \le f$）；
2. **原生结构层 $u$**：S8S10 10 标签规则的总提交次数（含 $\beta$、`dup`、`era` 与需求控制，不含任何记账管理步）；
3. **物理交互层 $u + b$**：在严格无标签边的纯 Lafont 机器 `BipolarAF` 上执行 $\tau$ 所需的总主动对步数，其中 $b = T_{\mathrm{silent}}$ 为显式管理者节点触发的静默吸收步数；
4. **Word-RAM 层 $T_{\mathrm{RAM}}$ 与并行深度层 $L$**：在 $O(\log(n+u))$-位宽字长 RAM 上维护压缩记账数据结构与裁决所有碰撞的总机器操作数 $T_{\mathrm{RAM}}$，以及在并行调度（如第 5 节的非阻塞 `WaitPair` 架构）下的关键路径长度 $L$。

清晰地区分 $u$、$u+b$ 与 $T_{\mathrm{RAM}}$ 至关重要。后文第 6.3 节还将展示，实证测量中还必须把编译期成本 $T_{\mathrm{compile}}$ 与指数级范式回读税 $T_{\mathrm{BK}}^{\mathrm{readback}}$ 同内在规约记账成本 $T_{\mathrm{BK}}^{\mathrm{red}}$ 严格剥离。

![图 2. 四层复杂度分解模型、硬件原语严格分离谱系与三态复杂度对比](figures/fig2_potential_and_cost_hierarchy.png)

---

## 3. 代数记账与基于势能的物理复杂度

为绕开急切记账的 $\Omega(2^{\Omega(u)})$ 指数壁垒，我们将每条边上的历史记账算子延迟保存为不可变共享 DAG（称为**绳**，rope），仅在 `dupPos ⋈ dupNeg`（或单侧穿越）时将单个查询点按需推过绳 DAG。本节建立 `Pure-F+` 全双射代数语义，并依次证明物理交互步与 Word-RAM 操作数的两条核心势能定理。

### 3.1 `Pure-F+` 全双射二进流语义与 AG98 模型对比

在嵌套高阶复制下，跨越 `lam` 与 `dup` 所生成的层级重排并不满足加法交换律，而是服从 **Thompson 群 $F$** 的关系 $x_j \cdot x_i = x_i \cdot x_{j+1}$（$i < j$）。我们在系统中并行维护并完全机证了两套精确代数语义：

- **AG98 偏双射二进区间模型（主线 `Proto 6.1`）**：每个扇持有二进区间 $I = (s, b) \leftrightarrow [s + 0.b, s + 0.b + 2^{-|b|}) \subset [0, \infty)$，边上算子为带安全标记的偏双射 `Shift(m, delta, lo, all_safe, dir)`。该模型支持 $m \ge 1$ 的 `t-safe` 折叠，但在极化快路径与非紧负偏移对撞处需要 12 条机证边界守卫（Lean 4 形式化曾直接捕获其中 3 处静默破坏语义的缺失守卫，如反例 `CE4b`）。
- **`Pure-F+` 补码二进点全双射模型（极简线 `LS10`）**：受 Lambdascope 启发，将扇状态规范化为补码二进点（canonical complemented dyadic point）。

**定义 4（`Pure-F+` 规范二进点与基本移位生成元 `[机证]`）.** 记 $\mathcal{P} = \{ (s, \sigma) \in \mathbb{N} \times \{0,1\}^* \mid \mathrm{stripOnes}(\sigma) = \sigma \}$，其中 $\mathrm{stripOnes}$ 剥去比特串末尾所有连续的 `1`。每个规范点 $(s, \sigma)$ 唯一对应 $(0, \infty)$ 中的实数
$$\Psi(s, \sigma) \;=\; s + 0.(\sigma \cdot 1^\infty) \;\in\; (s, s+1].$$
对任意深度参数 $m \in \mathbb{N}$，基本前向移位算子 $x_m : \mathcal{P} \to \mathcal{P}$（及其精确逆 $x_m^{-1}$）在槽位 $s < m$ 上恒等不变，而在 $s \ge m$ 上将 $(m, \sigma)$ 与 $(m+1, \sigma)$ 分别按二进分裂/合并映射：
$$x_m(s, \sigma) = \begin{cases} (s, \sigma), & s < m, \\ (m, 0\cdot \sigma), & s = m, \\ (m, 1\cdot \sigma), & s = m+1, \\ (s-1, \sigma), & s \ge m+2, \end{cases} \qquad x_m^{-1}(s, \sigma) = \begin{cases} (s, \sigma), & s < m, \\ (m, \sigma'), & s = m,\; \sigma = 0\cdot \sigma', \\ (m+1, \sigma'), & s = m,\; \sigma = 1\cdot \sigma' \text{ 或 } \sigma = \varepsilon, \\ (s+1, \sigma), & s \ge m+1. \end{cases}$$

在 `LambdascopeFPlusSoundness.lean`（95 条公开定理）中，我们机证了所有 $x_m^{\pm 1}$ 均为 $\mathcal{P}$ 上的**无异常全双射**（零 `Option::None` 失败分支、零 croissant、零 BOHM Branch B），关键守卫减半至 6 条，且提升算子 $\mathrm{lift}(d, R)$ 满足 $\mathrm{eval}(\mathrm{lift}(d, R), (s+d, \sigma)) = (s'+d, \sigma')$，允许在 $O(1)$ 内平移整棵共享绳 DAG。同时，$\beta$-归约服从机证的**普适 $\beta$-二分定理（Universal $\beta$ Dichotomy）**：仅凭 $O(1)$ 判定 $\mathrm{eval}(w_{ab}, (0, \varepsilon)).\mathrm{slot} \stackrel{?}{=} 0$ 即可发射 $\beta_{\mathrm{op}}$，且总满足尾部阈值 $\mathrm{ts}(\beta_{\mathrm{op}}) \ge 2$（`theorem_betaRope_ts_ge_two`）。

### 3.2 `BipolarAF` 与串行物理步线性势能定理

虽然边标签绳在工程实现中消除了管理节点，但在形式化语义上必须证明其等价于严格无标签边的纯 Lafont 交互网，且不引入超线性的内部管理步数。为此，我们在 `BipolarAF10TagCertificate.lean` 中定义了三角色吸收融合机 `BipolarAF`。

**定义 5（`BipolarAF` 三角色单元格与势能函数 `[机证]`）.** 物理交互网中的每个单元格必为三类角色之一：（1）原生核心单元 $\mathrm{core}(\tau, \vec{a})$，其中 $\tau \in \mathrm{Tag10}$ 且 $\vec{a} \in \{\mathrm{false}, \mathrm{true}\}^{\mathrm{ar}(\tau)}$ 记录各辅端口局部累积器是否非空；（2）单向管理者 $M_{\mathrm{pure}}$，承载单向绳段；（3）双向管理者 $M_{\mathrm{two}}$，承载双向合并绳段。定义全网非负整数势能
$$\Phi_{\mathrm{AF}}(G) \;=\; \sum_{v \in V(G)} w(v), \qquad w\bigl(\mathrm{core}(\tau, \vec{a})\bigr) = \sum_{i} \mathbf{1}[a_i = \mathrm{true}], \quad w(M_{\mathrm{pure}}) = 4, \quad w(M_{\mathrm{two}}) = 6.$$

全部改写规则分为 6 族静默吸收规则 `S1–S6`（管理者之间融合、管理者被核心单元辅端口或擦除子吸收）与 26 族原生提交规则 `C1–C26`。

**定理 1（串行物理步复杂度 `[机证]`）.** *对任意初始 10 标签网 $G_0$（规模 $n$）及任意调度的有限规约轨迹（含 $u$ 次原生提交步 `C1–C26` 与 $T_{\mathrm{silent}}$ 次静默吸收步 `S1–S6`），在势能权组 $(w_{\mathrm{pure}}, w_{\mathrm{two}}, \mathrm{rate}) = (4, 6, 21)$ 下恒有：*
1. *（单步势能下降与界定）每步静默吸收满足 $1 + \mathrm{born} + \Phi_{\mathrm{AF}}(G') \le \Phi_{\mathrm{AF}}(G)$ 且严格降势 $\Phi_{\mathrm{AF}}(G') + 2 \le \Phi_{\mathrm{AF}}(G)$；每步原生提交满足 $1 + \mathrm{born} + \Phi_{\mathrm{AF}}(G') \le \Phi_{\mathrm{AF}}(G) + 21$，其中 $(4, 6, 21)$ 是满足全部规则不等式的**唯一逐分量最小整数三元组**。*
2. *（物理工作量与静默步上界）总物理工作量满足 $W_{\mathrm{total}} + \Phi_{\mathrm{AF}}(G_{\mathrm{end}}) \le \Phi_{\mathrm{AF}}(G_0) + 21u$；计入休眠位势能后，对任意应用放置策略皆有*
$$T_{\mathrm{silent}} \;\le\; 14u, \qquad \text{且在全惰性 } \texttt{allLAPP} \text{ 放置下 } T_{\mathrm{silent}} \;\le\; 8u.$$

*证明概要.* 证法严格遵循局部单步势能摊还范式（类比 Gimenez & Moser 定理 1 的证明结构）。对 `S1–S6` 逐案检验：单向管理者被核心辅端口吸收时释放权重 $4$、最多点亮 1 位累积器（增势 $\le 1$），净降势 $\ge 3$；两个 $M_{\mathrm{pure}}$ 相遇融合为单个 $M_{\mathrm{two}}$ 时由 $4+4=8$ 降至 $6$，净降势 $2$；其余 `S3–S6` 皆净降势 $\ge 2$。对 `C1–C26` 枚举所有极化主端口配对与辅端口累积器掩码，最坏情形（`dupPos ⋈ dupNeg` 交换裂变为 4 扇并释放 4 个新管理者）的势能增量与新生单元数之和不超过 $21$。沿任意有限轨迹望远镜求和即得总工作量上界；将初始绑定树休眠槽位（`lam.1` 计 1 槽、`dupNeg.1/2` 计 2 槽）纳入精细势能后，由静默步每次至少消耗 2 单位势能即可推导出 $14u$ 与 $8u$ 的严格系数。$\square$

**推论 1（无无限静默段 `[机证]`）.** *在任意调度下，任意两次原生提交之间最多只能发生有限次（受当前势能 $\lfloor \Phi_{\mathrm{AF}}(G)/2 \rfloor$ 约束）静默管理步，系统永不因纯记账管理而活锁。实测在 `strong-reduction-tests` 最难 50 项（累计 170.9 万步）中，实际静默/原生比仅为 `0.506`（`0` 次证书违例）。*

### 3.3 四分量 Word-RAM 势能与有效分支因果记账

定理 1 解决了物理交互步数 $u + b = \Theta(u)$ 的问题，但在 Word-RAM 模型下，一次 `dupPos ⋈ dupNeg` 碰撞需要通过递归遍历共享绳 DAG 与记忆化前缀树来求值 $w_{ab}(p_a)$。若绳 DAG 中某个 `Cat` 节点被反复以不同前缀穿透，单次求值的摊还成本该如何刻画？在 `RAMPotentialAndEffectiveBranch.lean`（17 条公开定理）中，我们建立了第二层 RAM 感知势能框架。

**定义 6（四分量 RAM 势能与有效分支总数 `[机证]`）.** 对运行期状态 $S$（包含交互网、绳 DAG $D$、在途求值栈与局部记忆化缓存），定义四分量非负势能
$$\Psi(S) \;=\; \Phi_{\mathrm{net}}(S) + \Phi_{\mathrm{rope}}(S) + \Phi_{\mathrm{query}}(S) + \Phi_{\mathrm{memory}}(S).$$
对绳 DAG 中每个 `Cat` 节点 $g$ 及穿过 $g$ 的查询集合 $Q_g$，记 $B_{\mathrm{eff}}(g, Q_g)$ 为 $g$ 的局部记忆化前缀树中实际被命中或冷分裂的有效分支数，并定义全轨迹**有效分支总数** $B_{\mathrm{total}}(D, Q) = \sum_g B_{\mathrm{eff}}(g, Q_g)$。

**定理 2（四分量 RAM 势能与参数化有效分支上界 `[机证]`）.** *设任意带记忆化的二元求值递归满足精确调用树恒等式 $\mathrm{calls} = 1 + 2 \cdot \mathrm{misses}$，且单次底层基本绳/比特操作的代价受 $\mathrm{opCost}(N) = c_{\mathrm{op}} (\lfloor \log_2(2+N) \rfloor + 1)^c$ 约束（$N = n + u$）。则对任意执行轨迹 $\tau$：*
1. *（势能望远镜界）全轨迹总 Word-RAM 开销满足*
$$\sum_{i=0}^{m-1} \mathrm{RAMCost}_i \;\le\; \Psi(S_0) + C \cdot c_{\mathrm{op}} \cdot \bigl(N + B_{\mathrm{total}}(D, Q)\bigr) \cdot \bigl(\lfloor \log_2(2+N) \rfloor + 1\bigr)^c.$$
2. *（因果记账定理）若存在映射 $\mathrm{charge} : \mathcal{B} \to \{0, \dots, u-1\}$ 将每条冷分支归责于某次原生步，且每步最大归责载荷 $\max_t \mathrm{stepLoad}(\mathrm{charge}, \mathcal{B}, t) \le K$，则严格有 $B_{\mathrm{total}} \le K \cdot u$，从而总 RAM 开销为 $\Psi(S_0) + C \cdot c_{\mathrm{op}} (1 + K) u \cdot \mathrm{opCost}(N)$。*

*证明概要.* 静默内部重排步（$d_i = 0, b_i = 0$）完全由 $\Psi$ 的严格下降支付（`theorem_ram_potential_silent_step`）；每次冷未命中在 `Cat` 节点的记忆化树中新增恰好一条有效分支，使调用总数受 $|Q_{\mathrm{top}}| + 2 B_{\mathrm{total}}$ 控制。因果记账定理则直接由离散双计数守恒恒等式 $\sum_{t=0}^{u-1} \mathrm{stepLoad}(\mathrm{charge}, \mathcal{B}, t) = |\mathcal{B}|$ 推出。$\square$

**推论 2（局部最坏分支秩与全局线性成本的严格分离 `[机证]` + `[证伪]`）.** *早期分析曾试图通过一致界定每个节点的局部复合分支秩 $\max_g \mathrm{cBr}(g) \le B$ 来推导全局多项式对数界。我们在 `RAMPotentialAndEffectiveBranch.lean` 中机证了两条相反方向的严格分离结果：其一，单纯的 $\sum_g \mathrm{cBr}(g) = O(\log N)$ 不足以阻止指数级叶数（`theorem_sumCBr_small_exponential_leaves` `[证伪]`）；其二，存在显式轨迹族使 $\max_g \mathrm{cBr}(g) = k \to \infty$（突破任意常数界 $B$），却依然满足 $\max_t \mathrm{stepLoad} \le 1$、$B_{\mathrm{total}} = u$ 与近线性总 RAM 成本（`theorem_unbounded_local_cBr_with_linear_B_total`）。*

这一结果将理论焦点从过于脆弱的“逐节点最坏秩”精准收束到了全局可摊还量 $B_{\mathrm{total}}$ 与单次底层操作成本 $\mathrm{opCost}(N)$。实测在全部 119 组 UTLC 基准上均有 $B_{\mathrm{total}}/u \le 8.12$ 与 $B_{\mathrm{total}}/N_{\mathrm{rope}} < 3.0$；如何将 $\mathrm{opCost}(N)$ 在指数级比特串长度下压回常数或多项式对数，则是第 4 节的核心任务。

---

## 4. 压缩求值、持久化双端队列与 `Transport` 证书内核

即使 $B_{\mathrm{total}} = O(u)$，无类型 $\lambda$-演算仍能通过极短的自组合项（如 `RC2^40`、`SqAltF0F1(5)`、`Comm4_Sq(3)`）在数千次原生步内构造出长达 $10^{13}$ 至 $10^{47}$ 比特的二进坐标。若以显式比特串存储状态，单次比较或移位即需指数时间。本节从自动机代数、热带剪枝、持久化双端队列与共归纳证明证书四个层次给出完整解法。

### 4.1 有限生成性与 2 状态 3 栈符号单向 DPDA

**命题 1（有限生成与恒定状态 DPDA 刻画 `[机证]`）.** *在 `BKAlgebraBounds.lean`（38 条公开定理）中，我们机证了如下两条关于 `Pure-F+` 记账代数的基石性质：*
1. *（四生成元完备编译）利用 Thompson 共轭恒等式 $x_{m+1} = x_0 \cdot x_m \cdot x_0^{-1}$（$m \ge 1$），任意包含 `id`, `bshift`, `cat`, `rev`, `lift` 的 `LSRope` 均可无损编译为四生成元字母表 $\{x_0, x_0^{-1}, x_1, x_1^{-1}\}$ 上的字；*
2. *（2 状态 3 栈符号 1-way DPDA）将规范二进点 $(s, \sigma)$ 编码为栈串 $s$ 个 `#` 后接 $\sigma$，则每个生成元在 $\mathcal{P}$ 上的作用均可由一台仅有 **2 个有限控制状态与 3 个栈符号 `{s0, s1, sHash}`** 的单向确定性下推自动机（无任何无界整数算术）一步精确模拟（`dpdaRun_eq_evalWord4`）。*

命题 1 说明：记账求值在计算本质上等价于在由共享 DAG 压缩生成的 Thompson-$F$ 字上运行一台恒定状态栈机。这立刻引出了两大加速机制——跳过无关子树与跳跃周期轨道。

### 4.2 热带包围盒、保序 `Pow` 轨道跳跃与双端缓冲持久化双端队列

**定义 7（热带包围盒半环与保序轨道跳跃 `[机证]`）.** 为每棵绳子树 $R$ 赋予 3 元热带（$\min$-$\max$-plus）同态摘要 $\mathrm{BBox}(R) = (\mathrm{lo}, \mathrm{ts}, \mathrm{sh}) \in \mathbb{N} \times \mathbb{N} \times \mathbb{Z}$，满足：对一切槽位 $s < \mathrm{lo}$ 有 $R(s, \sigma) = (s, \sigma)$（恒等不变）；对一切 $s \ge \mathrm{ts}$ 有 $R(s, \sigma) = (s + \mathrm{sh}, \sigma)$（纯整数平移）。复合规则在 $O(1)$ 内完成：
$$\mathrm{lo}(A \cdot B) = \min(\mathrm{lo}_A, \mathrm{lo}_B - \mathrm{sh}_A), \qquad \mathrm{ts}(A \cdot B) = \max(\mathrm{ts}_A, \mathrm{ts}_B - \mathrm{sh}_A), \qquad \mathrm{sh}(A \cdot B) = \mathrm{sh}_A + \mathrm{sh}_B.$$
其次，由于 Thompson 群 $F$ 保序作用于 $(0, \infty)$，任意元素 $R \in F$ 都不存在非平凡有限阶周期（`ropePow_no_nontrivial_cycle` `[机证]`）。由此，当周期性高阶递归（记作 **Mechanism A**，如 `RC2^40` 与 `MultiQuery`）产生幂次算子 $\mathrm{Pow}(R, e)$ 时，若当前查询点落入不变前缀流模式，算法以 $O(\log e)$ 的保序轨道跳跃直接跨过 $e = 2^{36}$ 次重复复合，无需展开任何比特。

然而，当程序属于 **Mechanism B**（由至少两个非对易 Rank-2 算子在反复平方下生成的非周期树，如 `SqAltF0F1` 与 `Comm4_Sq`）时，仅靠 `Pow` 轨道跳跃仍面临两座大山：（1）非周期大比特串的确定性判等（此前占总开销的 `91.5%`）；（2）在 `v3` 引擎打通判等后，剩余 `71.3%` 的开销集中于对不平衡 `CAT` 左脊反复执行小步头部弹出 `drop(k <= 20)`。

**定义 8（双端缓冲持久化可连接双端队列 `BufDeque` `[机证]` + `[实测]`）.** 为同时消除左脊下降税与 64 位长度溢出，我们在 `ls10_bk_rs_v35` 中将 `BitSlp` 压缩比特串升级为精确 `U256/I256` 长度（支持长达 $2^{256}-1 \approx 1.15 \times 10^{77}$ 比特），保持其对外句柄仍为单 64 位寄存器 `BitSlp(u64) = 8 B`，并引入受 Kaplan–Tarjan 持久化双端队列启发的三段式节点结构（见图 3(b)）：
- **`HeadBuf`（1..64 bit 左缓冲）**与 **`TailBuf`（1..64 bit 右缓冲）**：缓存持久化串的两端边界块，使任意短前缀弹出 `dropFront(k <= 20)` 与尾部拼接均在严格 **$O(1)$ 内完成而完全不触碰内部脊柱**；
- **`DequeCons` + 单所有权 `SharedCat` / `AvlCat`**：在共享引用计数 $>1$ 时保留 DAG 共享而不作破坏性旋转，并配合 `Weak<BitNode>` 缓存与几何倍增弱表垃圾回收，确保零泄漏。

在 `BidirectionalApartAndDeque.lean`（156 条公开定理）中，我们完整机证了 `BufDeque` 在满 64-bit 头缓冲下 `dropFront(k <= 20)` 的 $O(1)$ 零脊柱下降语义及其与 `Transport` 重叠判等的完全等价性。

![图 3. 零切片共归纳 Transport(L, X, Y, R) 证书内核与双端缓冲持久化双端队列 BufDeque](figures/fig3_transport_and_deque.png)

### 4.3 零切片 `Transport(L, X, Y, R)` 证书内核与线性校验定理

要攻克 Mechanism B 的确定性判等壁垒，关键观察在于：在 `SqAltF0F1` 与 `Comm4_Sq` 中，尽管两个待判等的比特串长达 $10^{13}$ 至 $10^{47}$ 比特且无全局周期性，它们并非来自任意黑盒直线程序（SLP），而是源自同一生成历史经由有界边界缓冲偏置后的自相似复制。如果在一般字母表 $S_0 = \{\mathtt{bit}, \mathtt{concat}, \mathtt{equal}\}$ 上要求不依赖 $\log N$ 的确定性 $O(\log^c |D|)$ 动态判等，等价于突破三十余年未解的静态 `SLP-EQ` $\tilde{O}(|G|)$ 难题 `[已证]`；但利用 $\lambda$-可达语法中的偏移共轭结构，我们可以彻底避免任何切片分配与 Jeż 重压缩回退。

在 `TransportCertKernel.lean`（3,715 行，160 条公开定理）中，我们形式化了一套**带类型代数证明系统与可执行 DAG 校验内核**。该系统包含 8 类带类型判断：`WordEq`（自由幺半群字相等）、`GroupEq`（Thompson-$F$ 群作用相等）、`IntervalEq`（二进区间局部相等）、`PointEq`（单点相等）、四边传输 `Transport(L, X, Y, R)`（语义为 $L \cdot X = Y \cdot R$，见图 3(a)）、三边传输 `Transport3`、区间守卫局部传输 `LocalTransport` 以及区间不变性 `MapsInto`。我们机证了严格的向下强弱蕴含链 $\mathtt{WordEq} \Rightarrow \mathtt{GroupEq} \Rightarrow \mathtt{IntervalEq} \Rightarrow \mathtt{PointEq}$ 及其全套不可逆反例。

**定理 3（`Transport` 证书内核可靠性与线性校验复杂度 `[机证]`）.** *设 `CertDAG` 是由哈希驻留表达式池 `ExprPool` 与至多 71 条推理规则（含 `REFL`, `SYM`, `TRANS`, `CONCAT`, `POWER`, `TRANSPORT_MUL`, `TRANSPORT_POW`, `TRANSPORT_COMPOSE`, `CONJUGATE_POW`, `THOMPSON_SHIFT`, `OMEGA_STAIRCASE_COLLAPSE` 与 `LOCAL_TRANSPORT_POW`）构成的有向无环证明图。定义可执行确定性校验函数 `checkCertDAG : CertDAG → Bool` 与显式 RAM 步数计费函数 `checkCost : CertDAG → Nat`。则：*
1. *（端到端可靠性 `checkCertDAG_sound`）若 `checkCertDAG dag = true`，则 `dag` 中每一个证明步所断言的代数判断在 `Pure-F+` 语义模型中皆严格成立；*
2. *（严格线性校验成本 `checkCertDAG_cost_linear`）对任意证明图 `dag`，其校验代价完全独立于表达式展开后的指数级比特长度 $2^m$，且严格满足*
$$\mathrm{checkCost}(\mathrm{dag}) \;\le\; 8 \cdot |\mathrm{dag}|.$$

*证明概要.* 表达式池中每个节点按整数索引 $O(1)$ 引用，不执行字展开；每条校验规则仅做至多常数次（$\le 8$ 次）索引相等比较或带符号偏移算术检查。对 `dag` 的数组前缀作数学归纳，由 71 条局部规则在自由幺半群与 Thompson-$F$ 作用下的语义保持性即得全局可靠性。$\square$

**例 2（$2^{60}$ 次共轭幂与中插平方族的紧凑证书 `[机证]`）.** 借助定理 3，两个经典的指数级比特判等难题均坍缩为极小确定性证书：
1. **共轭幂跳（`CONJUGATE_POW`）**：考虑恒等式 $(u \cdot v)^{2^{60}} \cdot u = u \cdot (v \cdot u)^{2^{60}}$，其展开长度超过 $10^{19}$ 比特。在 `TransportCertKernel.lean` 中，一个 **$O(1)$ 步的显式 `CertDAG`** 仅用 `decide`（零自定义公理、零 `native_decide`）即在内核中瞬时完成机证。
2. **中插平方族（`Comm4_Sq` / `SqAltF0F1` 核心递推）**：考虑递推定义 $A_{i+1} = A_i \cdot C_i \cdot A_i$ 与 $B_{i+1} = B_i \cdot D_i \cdot B_i$（图 3(a) 下半部），其展开长度满足 $|A_k| = 2^{k+1} - 1 \ge 2^k$。若在归纳步中已知三边/四边传输 $L_i A_i = B_i R_i$ 与中间块传输 $R_i C_i = D_i L_i$，则只需 3 次 `TRANSPORT_COMPOSE` 即可将缓冲沿 $A_i \to C_i \to A_i$ 无切片滑移至右端。我们机证了显式构造定理：存在长度严格为 **$7 + 12k = O(k)$** 的 `CertDAG` 证明 $L_k \cdot A_k = B_k \cdot R_k$，使校验成本严格线性于深度 $k$。

在原生 Rust 引擎 `ls10_bk_rs_v35` 中，我们将零切片 `verify_overlap`（直接以 `I256` 偏移穿越 `HeadBuf`/`TailBuf`/`DequeCons`/`SharedCat`/`Repeat`，零切片堆分配）与并查集规范化结合，使全部 Mechanism B 基准达到 `trans_fb == 0`（零 Jeż 回退）；在 200 次恶意伪造的 128-bit Karp–Rabin 哈希碰撞攻击下，滚动哈希仅作候选索引而一切判等均由结构传输核验，取得 **`0 / 200` 误报**。

---

## 5. 两层同构执行（“IN for IN”）与并行并发

第 3–4 节在 Word-RAM 上构建了高效的外部记账引擎。然而，交互网最独特的优势在于其高度去中心化的细粒度并行性（恰如 Gimenez & Moser §§5–6 所着重分析的并行规约步长）。如果每次 `dupPos ⋈ dupNeg` 碰撞都必须停下整张网去调用一台外部顺序 CPU，并行交互网的硬件同构性便会荡然无存。本节提出并形式化分析**两层同构交互网架构（“IN for IN”）**：用交互网本身来计算交互网的记账。

### 5.1 零第三层 Meta-Meta-BK 的两层架构与非阻塞 `WaitPair`

表面看来，用交互网计算交互网的记账似乎会陷入无穷递归（Meta-BK 还需要 Meta-Meta-BK 吗？）。答案是**绝不会**。根本原因在于：Layer 0 规约的是完整高阶无类型 $\lambda$-演算，需要处理高阶复制扇相遇；而记账求值本身（命题 1 中的 2 状态 DPDA、热带包围盒比较、Thompson 移位折叠与零切片重叠校验）是**严格一阶、非高阶复制且强正规化终止**的计算。

如图 4 所示，我们的统一融合架构 `IN4IN` 由两层共用同一套局部主端口主动对改写织物的交互网组成：
- **Layer 0（完整 UTLC S8S10 网 + 非阻塞 `WaitPair`）**：绝大多数交互（`lam ⋈ app`、`lapp ⋈ frc`、`era ⋈ *` 以及同源 Layer-0 湮灭）均以全并行、无阻塞方式自由推进。当且仅当一对需要重路径裁决的 `dupPos ⋈ dupNeg` 相撞时，仅将这一对节点局部替换为挂起单元 `WaitPair(w_ab, p_a, p_b)` 并向 Layer 1 发射一条一阶求值查询，网中其余所有红对继续并发规约（实测单次运行中最高同时存在 **`13,120` 步在途规约** 与 **`132` 个并发活跃红对**）。一旦 Layer 1 返回布尔裁决 `ANN` 或 `COMM`，`WaitPair` 局部解挂并释放后续红对。
- **Layer 1（严格一阶强正规化 BK 元网）**：由四类一阶局部原语构成——（1）`NUM` 算术与移位原语（配合线性移动语义消除 `73%` 的临时 `ERA` 节点）；（2）**Thompson 前向移位阶梯折叠规则**；（3）**IO 组合子多对一 `MemoCell`**（经 `ERA` 引用计数实现零泄漏自动回收）；（4）一阶零切片 `TransportLCP`。由于 Layer 1 绝不产生高阶复制，其规约严格强正规化，彻底终结于两层。

![图 4. 两层同构 S8S10-IN4IN 执行架构与非阻塞 WaitPair 并发机制](figures/fig4_in4in_architecture.png)

### 5.2 硬件原语严格分离定理与 `Omega` 阶梯坍缩

探索“纯无状态 Lafont 交互网究竟能走多远，何时必须引入局部记忆化原语”揭示了一条极为精确的计算理论边界。

**定理 4（硬件原语严格分离谱系 `[机证]` + `[已证]` + `[实测]`）.** *在严格局部交互网执行模型中，以下三类机器的计算能力（以达到多项式对数记账交互步 $O(u \operatorname{polylog} u)$ 为准则）构成严格真包含链（见图 2(b)）：*
$$\mathsf{Model\ W3}\;(\text{无指针 } O(1)\text{-Word}) \;\subsetneq\; \mathsf{Pure\ Memo\text{-}Free\ Lafont + NUM} \;\subsetneq\; \mathsf{Actor\text{-}Memo\ IN4IN}\;(\mathsf{Model\ W2}).$$

*证明与实证依据.*
1. **$\mathsf{Model\ W3} \subsetneq \mathsf{Pure\ Lafont + NUM}$**：第 7.3 节将详述，我们在 `SnapshotCutWidthBounds.lean` 中无条件机证了无指针 $O(1)$-字局部状态在 `Pure-F+` 网上的表示无关鸽巢不可能性；而 100% 纯无 Memo 的二元 Lafont + `NUM` 元网（`prototypes/in4in_pure_lafont/`，`1,071/1,071` 零语义失配）不仅在 `tests_eal`（`8.50 L1/u`）与随机闭项（`3.74 L1/u`）上达到严格线性 $O(u)$，更能凭借 Thompson 前向移位折叠以 $O(1)$ 空间线性处理 `Omega`。
2. **$\mathsf{Pure\ Lafont + NUM} \subsetneq \mathsf{Actor\text{-}Memo\ IN4IN}$**：在不含任何记忆化的纯 Lafont 交互网上，每当一条共享绳 DAG（深度 $d$）被多个**不同输入点** $x_1 \neq x_2$ 反复穿透时，一阶复制扇不得不将整棵共享 DAG 沿二叉树展开重算，迫使 `RC2^k` 精确付出 $\Theta(2^k)$、`MultiQuery(k)` 付出 $\Theta(k \cdot 2^k)$、`unsafe_LS_btree(k)` 付出 $\Theta(3.35^k)$，并在 `dist_k`、`SqAltF0F1` 与 `Comm4_Sq` 上指数爆炸。引入多对一 IO 组合子 `MemoCell`（等价于局部 Actor 状态缓存，属于 `Model W2`）后，所有 10 个基准家族的 Layer-1 交互步数全部压回 $L_1 / (u \log_2^2 u) \in [0.16, 3.45]$，且满足 `106/106` 锁步一致、`95/95` 读回一致、`60/60` 十调度合流与 `108/108` 零内存泄漏。$\square$

**命题 2（Thompson 前向移位阶梯坍缩 `[机证]` + `[实测]`）.** *在 `Omega = (\lambda x. x x)(\lambda x. x x)` 的无休止归约中，朴素 `Actor-Memo IN4IN` 会在边上累积线性增长的阶梯绳导致 $0.83u$ 个活 `MemoCell`。利用在 `TransportCertKernel.lean` 中机证的 Thompson 前向移位恒等式*
$$x_2^{-k} \cdot x_0^{-1} \;=\; x_0^{-1} \cdot x_1^{-k}, \qquad \mathrm{lift}(1, w_k^{-1}) \cdot x_0^{-1} \cdot w_k \;=\; x_1^k \cdot x_0^{-(k+1)},$$
*将纯 Lafont 线发现的阶梯折叠规则合入融合版 `Actor-Memo IN4IN` 后，`Omega(50k)` 的活跃 `MemoCell` 数量直接坍缩 **`2,084×`** 至严格常数 **`20` 活格**（`max_L0 = 12`, `max_L1 = 8`, `L1/u = 27.83`），同时在全部 10 个家族上实现 `-13%` 至 `-34.4%` 的步数缩减。*

---

## 6. 案例研究与实证评估

效仿 Gimenez 与 Moser（POPL 2016）第 7 节（*Case Study: Higher Order*）以具体高阶程序检验理论框架的传统，本节系统呈现我们四套原生引擎与原型（`Pure-F+` Rust `ls10_bk_rs_v35`、AG98 Rust `ag98_proto61_rs`、$\Delta K$-Nets Rust 基线 `deltanets_baseline_rs`、融合版 `IN4IN`）在真实程序、经典对抗杀手、Mechanism B 超长比特族以及 2,029 项 BLC 信息论语料库上的实测数据。所有 Rust 引擎均为零外部 crate 依赖、零编译警告，且每次运行结束均经确定性断言验证 `live_ropes == 0 && live_bits == 0`（零内存泄漏）与精确 $\alpha$-等价范式核验。

### 6.1 真实世界 BLC 基准与自解释器塔

表 1 汇总了各引擎在标准强规约测试集 `strong-reduction-tests`（1,197 项，含 532 项 `tests_eal`）与 John Tromp 232-bit 闭自解释器 `uni.blc` 一层/两层自解释器塔上的实测表现 `[实测]`。

| 引擎 / 规约器 | `tests` (1,197)<br>1T (5s) / 4T (30s) | `tests_eal` (532)<br>通过 (耗时) | `uni.blc` 1 层塔<br>(1,197) | `uni.blc` 2 层塔<br>(前 50, 4T) | `Omega_100k`<br>活单元数 |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`Pure-F+` `ls10_bk_rs_v35`** | **`1,196` (`13.60 s`) / `1,197` (`19.98 s`)** | **`532` (`6.36 ms`)** | `1,114` *(v2.1 4T)* | **`50 / 50` (`7.18 s`)** | **`8`** ($O(1)$) |
| **AG98 `ag98_proto61_rs`** | **`1,196` (`11.03 s`)** | **`532` (`5.77 ms`, 100% L0)** | **`1,174–1,177`** *(超 `nf.c`)* | `35 / 50` *(1T)* | **`4`** ($O(1)$) |
| **融合版 `IN4IN`** | `106/106` 锁步 · `60/60` 十调度 | `40/40` (`15.3 L1/u`) | — | — | **`12` L0 / `8` L1 / `20` Memo** |
| **$\Delta K$-Nets (Rust 基线)** | `1,196` (`17.50 s`, `68.8%` 一元) | `532` (`10 ms`, `67.8%` 一元) | — | — | `12` (`0` 一元) |

三项结构性观察尤为突出：第一，借助静态 `orig_id` Layer-0 旁路（Theorem D1：`orig(a) == orig(b)` 且未跨源时直接零绳湮灭），`tests_eal` 532 项在仅 `32 B`（半条 L1 缓存行）的 `Layer0Cell` 上以 `5.77–6.36 ms` 零记账跑完，完全消除了最优规约在简单线性/EAL 程序上的常数税；第二，结合 `ClosedBox`（0 元闭 $\lambda$ 盒）与 1-Bit `solo` 短路，AG98 主线在 `uni.blc` 1 层塔上以 `1,174–1,177 / 1,197` 反超 Tromp 的 `nf.c`（`1,170 / 1,197`），而 `Pure-F+` 在极深嵌套的 2 层塔上实现 **`50 / 50`（100%）** 满分通过（`6.43–7.18 s`）；第三，在 10 万步无界循环 `Omega_100k` 上，两套原生 Rust 引擎分别仅维持 `4` 与 `8` 个活单元（优于 $\Delta K$-Nets 的 `12` 个单元），零堆比特分配。

### 6.2 经典对抗杀手与 Mechanism B 超长比特标度坍缩

在经典对抗家族（Mechanism A）上，`ls10_bk_rs_v35`（集成 Tarjan `rc == 1` 路径压缩、内联 `hf_wide` 符号区间宏与 `Pow` 轨道跳跃）全面消除指数与平方退化：`dist_12`（急切方案需 637 万断点）仅耗时 **`1.54 ms`**（`T_BK/u = 53.08`）；`RC2^40_NOT_C2g`（$3.30 \times 10^{12}$ bit）在 AG98 与 `Pure-F+` 上分别仅需 **`0.316 ms`** 与 **`3.82 ms`**；`MultiQuery(24)`（$5.03 \times 10^7$ bit）仅需 **`2.55 ms`**（`T_BK/u = 28.27`）；`unsafe_LS_btree(40)` 仅需 **`13.73 ms`**（`T_BK/(u log2 u) = 4.55` 随深度递减）；`evo_1034_200k` 耗时 **`516.4 ms`**（$\alpha = 1.14$）。与之形成鲜明对照，忠实实现的 $\Delta K$-Nets 基线在 `dist_5`（呈 $\Theta(9^k)$ 爆炸）、`LS_btree(8)` 与 `C2^4` 上即全部超时。

更具决定性的是对 **Mechanism B**（非对易双生成元平方树）的正面攻克。表 2 与图 5(a) 给出了 `ls10_bk_rs_v35`（`BufDeque` + 精确 `U256/I256` + 零切片 `Transport`）相较前代 `v3`（默认 `tarjan=Halving`）的完整实测轨迹 `[实测]`：

| Mechanism B 基准 | $u$ | `v3` 耗时 (`Halv` / `None`) | **`v3.5` 耗时** | 加速比 | `T_BK / u` | **`T_BK / (u log₂² u)`** | `tFb` | 精确最大比特长 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `SqAltF0F1(1)` | 143 | `0.35 / 0.36 ms` | **`0.296 ms`** | `1.18×` | `60.03` | **`1.171`** | **`0`** | `87` |
| `SqAltF0F1(2)` | 445 | `1.72 / 2.66 ms` | **`1.217 ms`** | `1.41×` | `84.67` | **`1.094`** | **`0`** | `3,612` |
| `SqAltF0F1(3)` | 1,419 | `43.06 / 26.06 ms` | **`5.685 ms`** | `7.57×` | `106.27` | **`0.969`** | **`0`** | `2,193,628` |
| **`SqAltF0F1(4)`** | 4,889 | `18,927 / 2,603 ms` | **`23.01 ms`** | **`822.7×`** | **`134.44`** | **`0.895`** | **`0`** | `3.10 × 10¹¹` |
| **`SqAltF0F1(5)`** | 17,959 | *超时 / `u64` 溢出* | **`125.07 ms`** | **$\infty$** | **`173.60`** | **`0.869`** | **`0`** | **`2.76 × 10²¹`** |
| `Comm4_Sq(1)` | 561 | `3.06 / 2.97 ms` | **`1.649 ms`** | `1.86×` | `75.25` | **`0.902`** | **`0`** | `9,364` |
| **`Comm4_Sq(2)`** | 6,735 | `18,209 / 8,502 ms` | **`34.36 ms`** | **`529.9×`** | **`130.28`** | **`0.806`** | **`0`** | `1.31 × 10¹³` |
| **`Comm4_Sq(3)`** | 98,337 | *不可能 (`> u128`)* | **`3,827 ms`** | **$\infty$** | **`310.66`** | **`1.129`** | **`0`** | **`2.87 × 10⁴⁷`** |

在 `SqAltF0F1(1..5)` 上，跨越 21 个数量级的比特长度，`v3.5` 将最小二乘幂律标度指数从 `v3` 的 $\alpha = 2.6688$ 压降至 **$\alpha = 1.2139$**（$R^2 = 0.9997$），且比值 $T_{\mathrm{BK}} / (u \log_2^2 u)$ 跨全 5 级严格单调递减（`1.171 → 0.869`）。在超越 `u128::MAX` 的 `Comm4_Sq(3)`（48 位十进制比特长）上，`v3.5` 于 `3.83 s`（`t=none` 为 `3.61 s`）内以零回退（`tFb = 0`）、零队列重填（`deqR = 0`）原生停机，总指数从 `2.9827` 降至 **$\alpha = 1.2751$**（$R^2 = 0.9995$）。

![图 5. Mechanism B 双对数标度坍缩与 7 阶语言分层双重相变定位](figures/fig5_mechanism_b_scaling.png)

### 6.3 2,029 项 BLC 信息论审计：辛普森悖论反转与高熵典型性

为回答“哪些 $\lambda$-项在信息论意义下真正触发高记账开销”，我们在 6 个分层共 **2,029 个闭 BLC 程序**（含 532 项 `tests_eal`、665 项 `tests_non_eal`、58 项对抗项、60 项 `uni.blc` 塔、570 项经精确二维动态规划均匀采样的闭随机 BLC 项 $L_{\mathrm{BLC}} \in [20, 400]$，以及 144 项禁止空 $K$-擦除的相关随机对照项）上剥离编译成本与范式回读税（如 `C2^4` 的回读税高达规约记账的 $684\times$），精确测定了纯粹规约记账 $T_{\mathrm{BK}}^{\mathrm{red}} / u$ `[实测]`：

1. **辛普森悖论反转（Simpson's Paradox Reversal）**：表面上看，源码长度 $L_{\mathrm{BLC}}$ 与 $T_{\mathrm{BK}}^{\mathrm{red}}/u$ 呈强正相关（Spearman $\rho_s = +0.5886$），但这纯粹是运行时长 $\log_2 u$ 的混杂效应（$\rho_s(\log_2 u) = +0.7183$）。一旦固定 $\log_2 u$，相关性立即翻转为强负相关 $\rho_{\mathrm{partial}}(L_{\mathrm{BLC}}) = \mathbf{-0.3539}$，而运行放大率 $\gamma = \log_2(2+u)/L_{\mathrm{BLC}}$ 翻转为强正相关（控 $\log_2 u$ 为 $+0.3590$，控 $L_{\mathrm{BLC}}$ 为 $\mathbf{+0.5593}$）。即：**源码越短、放大率越高（柯氏复杂度越低），单位步记账强度越高**。
2. **关键反转（The Crucial Flip）**：同一低柯氏复杂度在显式一元记账与压缩 `Pure-F+` 间造成极端分化——显式一元 Lambdascope 在 `88.9%` 的硬非 EAL 项与 `63.8%` 的对抗项上撞 60k 步上限，而压缩 `Pure-F+` 正是利用其低信息量，将 `Comm4_Sq(2)` $1.31 \times 10^{13}$ bit 压至仅 $|\mathcal{T}|/u = 1.992$ 个等价类（压缩比 $9.74 \times 10^8\times$）。
3. **高熵随机项近乎 EAL**：精确均匀随机闭项 `99.0%` 停机、`83.2%` 在 Layer 0 零 BK 完成（中位数 `0.00/u`，最大值 `4.99`）；即使完全禁用 $K$-擦除（`random_relevant`），仍有 `76.3%` 零 BK 完成（最大值 `3.26`）。高熵破坏了触发深度非对易记账所需的相干高阶自组合结构。
4. **证伪 STLC 类型阶单调性 `[证伪]`**：`is_stlc` 是极陡峭的二元分界（`tests_eal` 100.0% 可简单类型化 vs. `tests_non_eal` 仅 0.6%，$\rho_s = -0.7075$），但在 STLC 内部，主类型阶 `principal_type_order` 与记账强度统计无关（$\rho_s = -0.0648, p = 0.113$），真正的主导结构变量是非线性绑定嵌套深度 `nonlin_nesting_depth`（$\rho_s = +0.6488$）。

---

## 7. 可达性边界、下界与机械化形式验证

在实证展示近线性收敛的同时，严格的理论分析必须回答：为何一般 Thompson-$F$ 直线程序（如 `BFLW_QBF` 编码的量化布尔电路）在单点求值下会触发指数级分支 $B_{\mathrm{total}} = \Omega(2^n)$，而闭 $\lambda$-演算可达网却始终停留在 $cBr \le 2$？本节刻画这一可达性鸿沟、信息论下界以及 Lean 4.24.0 机械化验证总库。

### 7.1 `S0→S3` 可观察性–压缩对偶与双重相变

我们将一般二进制 SLP（`S0`）至完整闭 $\lambda$-项规约（`S3`）的编译链路拆分为四级审计（`RandSLP`, `Fib`, `TM`, `BFLW_QBF`），得到精确分离定理：

**定理 5（`S0→S3` 可观察性–压缩对偶 `[已证]` + `[实测]`）.** *从一般二进制 SLP（`S0`）到 `Pure-F+` 历史绳（`S1`）的编译严格零膨胀（$|R_G| = |G| + 1$，20/20 用例逐比特一致）。真正的分离壁垒位于 `S1 → S2/S3`（$\lambda$-可达性），呈严格二分：*
1. *（不可观测规范压缩）闭 $\lambda$-项确实能用 $u = 5|G| + O(1)$ 步将展开长度 $N = 2^{\Theta(|G|)}$ 的任意 SLP 压进单条绳边（如 `E_I4I5` 在 `TM(10)` 上以 $u = 144$ 步生成展开长度 `47,094` 的边），但**当且仅当**使用 $\beta$-等价恒等组合子（`dc = 0`）；由机证的规范不变性定理 `theorem_same_nf_gauge_invariance`，该边对所有 `dupPos ⋈ dupNeg` 完全不可观测（等价类数为 `1`），无法编码判等或分支控制。*
2. *（可观测展开税）一旦比特串被用于可观测计算（如 `E_lin_dlist`、`E_F0F1` 或 `lam_QBF`），交互网必须付出 $u = \Omega(N)$ 的原生展开步（如 `Fib` 上精确 $u = 10N+10$、`TM` 上 $u = 20N+19$、`lam_QBF(2..5)` 上 $u = 156 \to 1{,}242$），从而把内部求值开销摊平至 $B_{\mathrm{total}}/u = O(1)$。*

此外，针对先前启发式假设 `F01_cpt_eval == 0`（断言闭 $\lambda$-项绝不在紧支撑子群 $F_{(0,1)}^{\mathrm{cpt}}$ 节点上产生活跃移动），我们以最小闭项 **`M1_Bb68_nested_C2`**（$u = 108$，1 次内部斜率 $-2$ 活跃移动）与标准 FIFO 项 **`M3_Bb68_SqAlt(1..3)`** 诚实将其 **`[证伪]`**；但同时证明：在全部 `229 / 229` 项红队攻击中，`BFLW` 式指数放大仍被**四支柱障碍**（`ts(w_beta) ≥ 2` 外壳不可嵌套、`Same-NF` 规范结果刚性、`Kirchhoff H¹ = 0 + F4` 配对出入耦合、`Way-1` 展开税）死死封锁（`f01_cBr = 1` 恒定，全局 `max_cBr ≤ 2`）。

在类型系统维度，图 5(b) 展示了我们在 100% 停机的自传递 `fix` 阶梯上精确定位的**双重相变** `[实测]`+`[已证]`：
- **相变 I（Rung 4 $\to$ Rung 5）**：`EAL`、`STLC_k`、`STLC_k + tail_fix` 与 `STLC_k + first_order_fix` 均只产生常数或线性比特深度（$6n+1 = \Theta(u)$）且 $T_{\mathrm{BK}}/u$ 严格平坦；直到 **Rung 5（`STLC_k + higher_order_fix`）** 将高阶不动点反馈进 Church 复制控制（`RC2^k`），**Mechanism A**（指数比特深度 $2^{\Theta(u)}$）骤然开启，而 `|T| = 0`（无 Mechanism B）。
- **相变 II（Rung 5 $\to$ Rung 6）**：跨越所有 Rung 1–5 均有 `|T| == 0`；直到 **Rung 6（零自应用的 Rank-2 System F** 配合 $\ge 2$ 个非对易算子 `F0/F1` 平方组合），**Mechanism B**（非对齐 `Transport` 残差 `|T| = 2 → 13,416`）才骤然开启——证明 Mechanism B 的数学根源是**非直谓多态与非对易平方**，而非不动点或不终止性。

### 7.2 $\Lambda_{\le 2}$ 放置两极相变与三支柱慢速多项式饱和 `PolySatBK`

围绕单标记历史模型 `FrontCopyFanHistory`（上游 `s8s10-bookkeeping` 提出的单调追加历史）在二元扇出片段 $\Lambda_{\le 2}$ 上的适用性，我们在 600 余次锁步审计中确立了锋利的**两极相变**：
- **纯惰性 `allLAPP` 放置（`> 30,000` 次碰撞，`0` 误差 `[实测]`）**：在全部 300+ 次 `allLAPP + nfrc` 运行中，`dupPos ⋈ app` 规则**从未触发**（`dup_app == 0`），`Pure-F+` 的双向 `rev` 抵消恒为 `0`，因此单调追加历史无一例出错（但以 `10×–60×` 更多原生步 $u$ 为代价）。
- **标准最优共享 `allAPP` 放置（`[证伪]`）**：即使在最简单的 $\Lambda_{\le 2}$ Church 数 `RC2^3 = C2 (C2 C2)`（仅 48 步）上，第 24 步触发的 `dupPos ⋈ app` 翻转了正向扇极性，并与 `Pure-F+` 双向 `rev` 抵消耦合，使单调 `FrontCopyFanHistory` 产生假阴性并触发无限扇爆炸；而在 `L_C2^4` 第 84 步更出现 `Apart`-on-`ANN` 反例（单调词判定分离，真实却为湮灭），证实**双向可逆群结构在完整最优共享下不可替代**。

更进一步，为探索纯确定性、零随机、零展开、零 Jeż 的多项式时间上界证明路线，我们构建了三支柱饱和引擎 **`PolySatBK`**（结合因果 `Piece` 推理与极简 `PushTransport` Horn 规则）。在 75 个 UTLC 基准上，`PolySatBK` 达成 **`30,564 / 30,564`（`100.00%`）** 零缺口覆盖，且饱和闭包规模严格呈亚平方 $|Cl| \sim N^{1.00..1.81}$（`Comm4_Sq` 饱和步 $\sim N^{1.39}$）；而在阴性对照 `BFLW_QBF` 上，每增 1 个变量即暴涨 `2.3×–3.6×`，再次凸显 $\lambda$-可达网与一般 $F$-SLP 之间的本质鸿沟。

### 7.3 通信复杂度下界与表示无关 `Model W3` 分离

不依赖任何具体数据结构，我们在 `CommComplexityAndDynObsEquiv.lean`（48 条公开定理）、`Wave3CommBounds.lean`（6 条公开定理）与 `SnapshotCutWidthBounds.lean`（32 条公开定理）中建立了四级无条件信息论下界：

**定理 6（通信复杂度与表示无关快照下界 `[机证]` + `[已证]` + `[证伪]`）.**
1. *（单碰撞 `DISJ_1` 不可能 `[机证]`）任意等式 $a(x) = b(y)$、群陪集等式或双射边权单次跨越碰撞均因传递性无法计算单比特不相交性 `DISJ_1`（`bijective_dup_collision_not_disj1`）。*
2. *（窄割集三级通信壁垒 `[机证]` + `[已证]`）单向确定性割集归约自闭 $\lambda$-项 `Tuple-EQ_k`（$\Omega(u)$ bit）；单向随机割集归约自 `Tree-INDEX_k`（仅 $O(\log k)$ $\beta$-步，$\Omega(k)$ bit）；双向交互随机割集归约自交换子刻画 $[A(x), B(y)] = \mathrm{id} \iff x \cap y = \varnothing$ 与 `Tuple-DISJ_k`（$\Omega(u)$ bit）。同时机证**闭 $\lambda$-项规范不变性壁垒**（`theorem_radius_c_gauge_rigidity_no_eq`）：任何 1-线窄割面要传递 $k$ bit 语义可区分信息，无色骨架本身必付 $u_{\mathrm{cross}} = \Theta(k)$ 次结构交互。*
3. *（表示无关 `Model W3` 鸽巢下界 `[机证]` + `[证伪]`）摆脱显式长度前提，在 `Pure-F+` 网上无条件机证单线无指针 $O(1)$-字局部状态的不可能性；对于纯闭 $\lambda$-项，显式构造 `HyperPermMulti_k` 与 `SwapPairs_k` **`[证伪]`** 无色拓扑刚性（100% 相同无色拓扑仅靠分布式 BK 边权承载 $k!$ 与 $2^k$ 区分状态），同时机证单线 Thompson-$F$ 保序性禁止实现任何非恒等置换。*

### 7.4 统一 28 模块零 `sorry` Lean 4.24.0 形式化库

前述所有 `[机证]` 结果均汇聚于独立可离线一键验证的 **Lean 4.24.0 形式化总库**（`formalization/lean4/`，零 Mathlib、仅依赖 `Init`/`Std`，其中 27 模块 100% 独立、第 28 模块 `RAMCostCertificate.lean` 直接桥接上游 `s8s10-bookkeeping`）：全库共 **28 模块、31,602 行、1,321 条公开定理（总计 1,429 条）**，离线全量编译仅需 `139 s`，`0` 错误、`0` 警告、`0` `sorry`、`0` 自定义公理、`0` `native_decide`。表 3 按证明支柱列出全库核心资产：

| 形式化支柱 | 核心 Lean 4.24.0 模块（代表） | 机证核心内容 |
| :--- | :--- | :--- |
| **物理势能与 10-Tag 语义** | `BipolarAF10TagCertificate`, `UnifiedSafeRopeSoundness`, `LambdascopeFPlusSoundness`, `PureFPlus10TagAndSafeEta`, `EngineOptsSoundness` | `(4, 6, 21)` 最小势能与 $14u/8u$ 界；AG98 12 守卫与 `Pure-F+` 全双射；10-Tag 零求值需求控制；`Always-Move-Dup`、`bgSort` 与 1-Bit `solo` |
| **RAM 势能与组合代数界** | `RAMPotentialAndEffectiveBranch`, `PatriciaBitAltRank`, `BranchSkeletonF2Bound`, `ThompsonAbelianizationAndGrafting`, `KirchhoffAndDynCloneSoundness`, `BKAlgebraBounds`, `CausalCopyTax` | 四分量 $\Psi$ 与因果记账；CFP 阿贝尔化 $\Phi : F \to \mathbb{Z}^2$；Kirchhoff 上同调 `H1b`；`ts(w_beta) ≥ 2`；2 状态 3 栈符号 DPDA；无界 `cBr` 严格分离 |
| **`Transport` 内核与 `BufDeque`** | `TransportCertKernel` (`160` 定理), `BidirectionalApartAndDeque` (`156` 定理), `CertifiedTraceWitnesses` (`58` 定理) | 71 规则 `CertDAG` 校验可靠性与 `checkCost ≤ 8·|dag|`；$2^{60}$ 见证与 $O(k)$ 中插平方族；`BufDeque` $O(1)$ 头弹出；纯内核 `decide` 实时机证 7 个真实非 EAL 项（`SqAlt(1..2)`, `Comm4(1)`, `RC2^8`, `dist_4`）31 个非对齐 `Transport` 与 10,524 步 `BipolarAF` 轨迹 |
| **通信、快照与模型分离** | `CommComplexityAndDynObsEquiv`, `Wave3CommBounds`, `BKModelHierarchySpec`, `Addendum2Synthesis`, `SnapshotCutWidthBounds` | `DISJ_1` 不可能、交换子 `DISJ_k`、规范不变性壁垒；表示无关 `Model W3` 鸽巢下界与保序单线置换障碍 |

---

## 8. 相关工作

**最优规约与括号/层次记账系统.** Lamping（1990）首次给出了 $\lambda$-演算最优规约的局部图算法，Gonthier、Abadi 与 Lévy（1992）借线性逻辑几何语义澄清了其括号（bracket/croissant）机制，Asperti 与 Guerrini（1996–1998）及其 BOHM 实现将算法推广至完整高阶规约并引入安全（safe）折叠优化。van Oostrom、van de Looij 与 Zwitserlood（2004）提出的 Lambdascope 用更简洁的分隔符（delimiter）体系简化了 Lamping 规则。然而，正如 Asperti 与 Mairson（1998）以及我们的 `dist_k` 与 BLC 审计所证实，一切将括号或分隔符作为显式一元节点逐个传播的方案，在面对高放大率自组合项时均会产生相对于原生步 $u$ 的指数级记账膨胀。本文的 `Pure-F+` 与 AG98 双线架构保留了严格局部性，却以懒惰共享绳 DAG、热带包围盒与零切片 `Transport` 彻底消除了显式一元括号墙。

**交互网编码与 $\Delta$-Nets.** Mackie（2000, 2004）系统研究了交互网上的高效非最优与半最优 $\lambda$-编码；近期 Salvadori（2025）提出的 $\Delta K$-Nets 在多端口层次扇上取得了简洁实现。我们在同一 Rust 基准框架下对 $\Delta K$-Nets 的忠实对比表明：其在 `tests_eal` 上仍需支付 `67.8%` 的一元交互步，且因未采用压缩绳与共归纳判等，在 `dist_5` 上即遭遇 $\Theta(9^k)$ 爆炸并在 `LS_btree(8)` 与 `C2^4` 上超时。

**交互网复杂度分析与 Gimenez–Moser（POPL 2016）.** 本文在理论方法论上与 Gimenez 和 Moser（POPL 2016）的奠基性工作 *"The Complexity of Interaction"* 高度互补。Gimenez 与 Moser 针对**弱规约、带显式盒（boxed）**的交互网，通过带尺寸注解的线性逻辑类型系统与调度关联的静态势能函数，给出了串行交互步数与并行归约深度的紧致界定，并展示了高阶案例（Church 数与高阶迭代器）下的自动化复杂度推导。相较之下，本文聚焦于**强规约、无盒（box-free）的完整无类型 $\lambda$-演算最优交互网**：由于不存在静态尺寸类型或全局盒边界，复杂度瓶颈不再仅是结构红式数 $u$，而是动态演化出的非阿贝尔 Thompson-$F$ 局部记账代价。我们的四层成本模型、`(4, 6, 21)` 物理势能（定理 1）、四分量 Word-RAM 势能 $\Psi$（定理 2）、线性校验 `Transport` 证书（定理 3）以及带非阻塞 `WaitPair` 的两层同构并发架构（定理 4），在动态运行期维度上直接回应并推进了 Gimenez 与 Moser 在其论文第 9 节中提出的未来愿景——将交互网的复杂度分析拓展至*非弱规约、最优串行规约与并行规约*。

---

## 9. 结语与开放问题

本文围绕“撤去全局预言机后，完整无类型 $\lambda$-演算最优规约的局部记账真实代价为何”这一核心问题，给出了从代数语义、势能定理、确定性证书内核、两层同构交互网硬件织物到 28 模块 Lean 4.24.0 机械化验证与原生 Rust 实证的完整解答。工程与算法层面，Mechanism A 已被压至线性/近常数，Mechanism B 在跨越 48 位十进制比特长的 `Comm4_Sq(3)` 上以零回退、零泄漏压入 $u^{1.3}$ 以内；架构层面，融合版两层 `IN4IN` 首次同时实现全 10 族近线性步数与 `Omega` 严格 $O(1)$ 空间；形式化层面，从物理势能到真实非 EAL 执行轨迹校验的可信计算基已全面落成。

秉持严格的证据纪律，整个研究纲领目前精确收束为以下三条清晰、干净且尚待证明的 **`[开放]`** 理论前沿：

1. **完整 `allAPP` UTLC 的无条件有效分支上界（`[开放]`）**：在不预设紧支撑边仅来自 `dc = 0` 恒等组合子的前提下，从 S8S10 的 `Kirchhoff` 上同调、`ts(w_beta) ≥ 2` 与 Hyland–Ong 参数性（`F4`）出发，无条件证明对一切闭无类型 $\lambda$-项均有 $B_{\mathrm{total}}(D, Q) = O(N \operatorname{polylog} N)$（彻底排除 `BFLW` 式双边指数放大而不付出 $\Omega(2^n)$ 原生步）。
2. **`Transport` 证书规模的普适多项式对数界（`[开放]`）**：将定理 3 中已对共轭幂与中插平方族机证的 $O(k)$ 证书规模，推广为对一切闭 UTLC 规约轨迹均成立的 $\mathrm{CertSize}_{\mathcal{P}}(D_{\mathcal{T}}, Q_{\mathcal{T}}) = O(N \operatorname{polylog} N)$；或借助 `PolySatBK` 的三支柱饱和系统给出完整 UTLC 确定性多项式记账的首个无条件存在性证明。
3. **纯 UTLC 单区域表示无关 `Model W3` 下界（`[开放]`）**：在已对 `Pure-F+` 网无条件机证表示无关单线 `Model W3` 不可能性、并机证单线 Thompson-$F$ 保序性禁止非恒等置换的基础上，彻底判定闭 UTLC 能否借助单调子集注入将超多项式区分状态汇聚至 $O(1)$ 条非桥边，从而完成纯无类型 $\lambda$-演算上的无条件 `Model W3` 封口。

---

## 参考文献

1. **A. Asperti and S. Guerrini.** *The Optimal Implementation of Functional Programming Languages.* Cambridge Tracts in Theoretical Computer Science, Vol. 45, Cambridge University Press, 1998.
2. **A. Asperti and H. G. Mairson.** Parallel Beta Reduction is not Elementary Recursive. In *Proceedings of the 25th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '98)*, pp. 303–315, 1998.
3. **J. W. Cannon, W. J. Floyd, and W. R. Parry.** Introductory Notes on Richard Thompson's Groups. *L'Enseignement Mathématique*, 42(2):215–256, 1996.
4. **S. Gimenez and G. Moser.** The Complexity of Interaction. In *Proceedings of the 43rd Annual ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '16)*, pp. 243–255, 2016.
5. **G. Gonthier, M. Abadi, and J.-J. Lévy.** The Geometry of Optimal Lambda Reduction. In *Proceedings of the 19th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '92)*, pp. 15–26, 1992.
6. **A. Jeż.** Recompression: A Simple and Powerful Technique for Word Equations. *Journal of the ACM*, 63(1):4:1–4:51, 2016.
7. **H. Kaplan and R. E. Tarjan.** Purely Functional, Real-Time Deques with Catenation. *Journal of the ACM*, 46(5):577–603, 1999.
8. **Y. Lafont.** Interaction Nets. In *Proceedings of the 17th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '90)*, pp. 95–108, 1990.
9. **J. Lamping.** An Algorithm for Optimal Lambda Calculus Reduction. In *Proceedings of the 17th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '90)*, pp. 16–30, 1990.
10. **J.-J. Lévy.** *Réductions correctes et optimales dans le lambda-calcul.* Thèse d'État, Université Paris VII, 1978.
11. **I. Mackie.** Efficient $\lambda$-Evaluation with Interaction Nets. In *Proceedings of the 15th International Conference on Rewriting Techniques and Applications (RTA '04)*, LNCS 3091, pp. 155–169, 2004.
12. **L. Salvadori.** $\Delta$-Nets: Interaction Nets for Optimal Reduction. *arXiv preprint arXiv:2505.20314v4*, 2025.
13. **J. Tromp.** Binary Lambda Calculus and Combinatory Logic. In *Randomness and Complexity, from Leibniz to Chaitin*, pp. 237–260, World Scientific, 2007.
14. **V. van Oostrom, K.-J. van de Looij, and M. Zwitserlood.** Lambdascope: Another Optimal Implementation of the Lambda-Calculus. In *Workshop on Algebra and Logic on Programming Systems (ALPS '04)*, 2004.
