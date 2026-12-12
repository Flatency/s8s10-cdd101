# S8S10 最优规约 Bookkeeping（BK）深度原理解析：数学原理、五级压缩、规约传递机制与字节级内存布局

> **定位与读者**：本文是一份面向一般程序语言（PL）学者的自包含技术白皮书。假设读者熟悉 λ-演算、强 β-规约与基础 Lafont 交互网（主端口主动对改写、扇节点 `DUP` 的湮灭与交换），但不假设任何本项目先验背景。文中所有数据与字节尺寸均对应当前冻结的 **Rust v3（AG98 `s8s10_bk_rs_v3`）**、**Rust v2（Pure-$F^+$ `ls10_bk_rs_v2`）** 以及 **14 模块 Lean 4.24.0 机证库（14,053 行 / 541 定理 / 0 `sorry`）**。

---

## 一、数学原理：BK 信息在数学上到底是什么？

在最优 λ-规约中，BK 只有一个根本职责：**当网络中一个正向复制扇 `DUP+` 与一个负向汇聚扇 `DUP-` 主端口迎面相撞时，精确裁决它们究竟来自“同一次共享复制”（应当湮灭抵消），还是来自“两次独立复制”（应当相互穿透交换）**（见 **Figure 1**）。

![Figure 1. Fan Collisions, Dyadic Interval Semantics, and Lazy GCSafeRope](./figures/fig1_dyadic_bk_geometry.png)

### 1. 为什么普通整数层会算错？——从整数到 Thompson 群 $F$ 的二进区间
在直觉上，我们很想给每个 `DUP` 贴一个整数层号 $k \in \mathbb{N}$，每次穿过 `lam` 加 1。但这在高阶嵌套复制下必然算错，因为复制边界的嵌套重排并不满足加法交换律，而是服从 **Thompson 群 $F$** 的非阿贝尔关系（典型生成元 $B_i$ 满足 $B_i \cdot B_{i+1} \neq B_i \cdot B_i$）。再加上 β-归约释放作用域所需的单纯余面算子（dereliction $C_i$），每条连线在数学上承载的是**半直线 $[0, \infty)$ 上的分段仿射二进映射**。

我们当前并行维护并完全机证了两套精确代数模型（见 **Figure 4A-1**）：
1. **AG98 精确二进区间模型（主线 `Proto 6.1`）**：
   - 每个 `DUP±` 节点的状态是一对 `(slot: u64, bits: BitSlp)`，精确对应半开二进区间
     $$I = (s, b) \;\longleftrightarrow\; \bigl[\,s + 0.b,\; s + 0.b + 2^{-|b|}\,\bigr) \subset [0, \infty).$$
   - 边上算子为带安全标记的偏双射 `Shift(m, delta, lo, all_safe, dir)`：对槽位 `< lo` 的区间原样放行；对槽位 `> m` 的区间作平移或二进分裂。
   - 优势：支持 $m \ge 1$ 的 `t-safe` 延迟折叠（在 `uni.blc` 自解释器等深层嵌套作用域上极其紧凑）；代价：需要 **12 条 Lean 4 机证边界守卫**（包括 BOHM Branch B 与 14C 非紧负偏移对撞守卫）。
2. **Pure-$F^+$ 补码二进点全双射模型（极简备选 `LS10`）**：
   - 受 Lambdascope 启发，将状态编码为补码二进点
     $$\Psi(s, \mathrm{stk} \cdot 1^\infty) = s + 0.(\mathrm{stk} \cdot 1^\infty) \in (s, s+1] \subset (0, \infty).$$
   - 此时所有基本算子 `bshift(m, k)` 都是 $(0, \infty)$ 上的**无异常全双射**（Lean 4 Module 9 机证：零 `Option::None` 失败分支、零 croissant、零 Branch B），关键守卫直接减半为 **6 条**，且原生 `lift(child, d)` 可在 $O(1)$ 内把整棵绳子平移 $d$ 层并共享同一棵缓存树。

![Figure 4. Mathematical Principles and 5-Stage Lossless BK Compression Pipeline](./figures/fig4_math_and_compression_principles.png)

### 2. 热带包围盒半环（Tropical Bounding Box `(lo, ts, sh)`）
这是我们设计中把“代数”转化为“极速剪枝”的关键桥梁（见 **Figure 4A-2**）。任意一棵复合了成千上万个 `Shift` 的 `Cat(A, B)` 绳子树，其全局行为都在 $O(1)$ 内被压缩成 **3 个整数** 组成的热带半环（$\min$-$\max$-plus）同态摘要：
- **`lo`（最小触达槽位）**：对所有满足 $s < \mathrm{lo}$ 的查询区间，$f(s, b) \equiv (s, b)$ 恒等不变！
- **`ts`（尾部刚性阈值）** 与 **`sh`（渐近尾移）**：对所有满足 $s \ge \mathrm{ts}$ 的高位槽，$f(s, b) = (s + \mathrm{sh}, b)$ 纯整数平移！
- **复合公式（$O(1)$ 整数运算）**：
  $$\mathrm{lo}(A \cdot B) = \min(\mathrm{lo}_A,\; \mathrm{lo}_B - \mathrm{sh}_A), \qquad \mathrm{ts}(A \cdot B) = \max(\mathrm{ts}_A,\; \mathrm{ts}_B - \mathrm{sh}_A), \qquad \mathrm{sh}(A \cdot B) = \mathrm{sh}_A + \mathrm{sh}_B.$$
只要查询进入任何一棵庞大的 `Cat` 子树时发现 `slot < node.lo`，**整棵子树（无论内部嵌套多少万次历史复合）在 1 条比较指令内被彻底跳过！**

### 3. 三条深层全局不变量（解释为何 λ-可达网不会像随机群元素那样失控）
- **Kirchhoff 盒深上同调（Theorem H1b `[已证]`，582,431 条边零违例）**：整张网的每条有向边尾移满足 $\mathrm{sh}(w(u \to v)) = d(v) - d(u)$，其中端口势能 $d$ 仅在跨越 `lam` 时增 `+1`、其余 9 类节点全为 `0`。
- **CFP 阿贝尔化与交换子核归约（Lean Module 14 `[机证]` + Theorem H2d `[已证]`）**：Thompson 群的阿贝尔化 $\Phi(r) = (\alpha_0(r), \mathrm{sh}(r)) : F \to \mathbb{Z}^2$（核为单群 $[F, F]$）将任意边分解为 $r = x_0^{-a} \cdot c_r \cdot x_1^{-(b-a)}$，且求值分支秩在 $\pm 2$ 内完全由交换子核 $c_r \in [F, F]$ 决定。
- **Hyland–Ong 博弈语义拷贝索引参数性（Lean Module 11 Theorem F4 `[机证]`）**：无罪 λ-策略在任意冷求值叶子上满足 $f_R(s, \mathrm{pop}\cdot \pi(w)) = (s_{\mathrm{out}}, \mathrm{push}\cdot \pi(w))$，即对未读比特尾串 $w$ 严格双射等变，无法像任意电路那样按位偷看拷贝索引。

---

## 二、压缩原理：为什么急切方案必然指数爆炸，而我们如何做五级无损压缩？

在传统 BOHM / Optiscope / 急切森林 DAG 中，每次连线都会把两条边上的映射**急切展平（eager normalization）**。我们用纯 λ-项族 `dist_k`（原生步仅 $u = 67k + 251$）无条件证伪了所有急切方案：单条活跃边上会必然积累 **$12 \cdot 3^k = 2^{\Omega(u)}$ 个活跃、语义可观测的断点**。

我们的核心哲学是 **“绝不急切展平，五级正交无损压缩”**（见 **Figure 4B**）：

1. **第一级：根本不产生 BK（Layer-0 静态 `orig_id` + `ClosedBox` + 1-Bit `solo`）**
   - **Theorem D1** 保证了在首次发生不同源扇交换（`orig(a) != orig(b)`）之前，全网同源扇必然湮灭。因此 **100.0% 的 EAL 测试（532/532）** 与 **77.2%–85.0% 的真实 `strong-reduction-tests`** 全程以 **0 根 Rope、0 个 Bit-SLP** 零税跑完。
   - **`ClosedBox`** 把静态闭 λ 封装为 0 元盒子，复制时 $O(1)$ 拷贝指针、擦除时 $O(1)$ 整块删除；**1-Bit `solo`** 标记网中无匹配 `DupPos` 的 `DupNeg`，一侧辅端口被 `EraNeg` 擦除时立即 $O(1)$ 短路——正是这两项把 `uni.blc` 自解释器塔从二次 $O(N^2)$ 压回线性 $O(N)$，在官方协议上以 **`1,177 / 1,197`** 反超 Tromp `nf.c`！
2. **第二级：极化快路径折叠（`t-safe` / 同位正移合并 / Brown–Geoghegan 排序 / 镜像抵消）**
   - 当边上只有单向极化偏移时，直接合并：同位正移 `Shift(m,+i) · Shift(m,+j) → Shift(m,+(i+j))` 把 10 万层深的 `ClosedBox` 列表脊柱压成 **1 个零堆分配的 16 字节 `InlineShift`**；
   - Pure-$F^+$ 中的 **Brown–Geoghegan 范式排序**（Lean Module 13 `[机证]`）按 $m$ 升/降序消去冗余溢出，使 `LS10` 1T 提速 **`3.58×`**；
   - 任意庞大的子绳 `R` 与其逆 `rev(R)` 相遇时，借助 `Weak` 指针 `_rev_ref` 在 **$O(1)$ 内整棵抵消为 `Id`**！
3. **第三级：懒惰 4-Kind 共享绳 DAG（`GCSafeRope`）+ 单所有权 `rc == 1` AVL 平衡**
   - 一旦遇到不可安全折叠的混合算子（`POL_MIX`），**立刻停止展平**，仅分配 1 个 $O(1)$ 的 `Cat(a, b)` 共享节点（全网总绳节点数严格受控于 $\#\text{RopeNodes} \le n + 20u$）。
   - **分享与平衡的精妙解法（Sprint 18E）**：对共享节点（`Arc::strong_count >= 2`）做 AVL 旋转会拆散平方共享、反慢 `15.4×`；因此我们只在 **`Arc::strong_count == 1`（严格未共享的线性链）** 时做 AVL 旋转，在线性链上达到精确 $O(\log k)$（提速 `38.6×`），对共享平方 DAG 实现 **0% 退化**！
4. **第四级：8 字节带标签 `BitSlp` + 64 字节分块叶 AVL `BitNode`**
   - 压缩二进比特串本身就是一棵平衡直线程序（SLP），单次拼接 $O(1)$、支持 **1,500 亿比特** 长串不爆内存；
   - 99.9% 的真实短比特串（`1..=56` 比特）与任意长度纯零串（最长 $2^{62}-1$ 个零）直接内联进 **1 个 8 字节 `u64` 寄存器**，**完全零堆分配**（`evo_1034_200k` 堆 `BitNode` 分配量为 **`0`**！）。
5. **第五级：两级每 `Cat` 节点局部前缀宏缓存（`K = 8` SoA FIFO + 懒惰 `lead_zeros` Z-Node Patricia）**
   - 每次求值穿过 `Cat` 节点时，记录一条极度压缩的**前缀宏规则** `(rev, slot, pop) → (s_out, push)`——含义是“只要输入区间的比特串以 `pop` 开头，无论后面跟着多长、多复杂的后缀 `w`，结果一律把前缀 `pop` 替换为 `push`、槽位变为 `s_out`，后缀 `w` 原封不动保留！”
   - **99.5%+** 的 `Cat` 节点只用内联的 **8 槽无锁环形 FIFO（`CatCache8`，命中纯只读、零堆分配）**；极少数热节点（工作集 `> 8`）才懒惰挂载节点私有的 **`lead_zeros` 索引 Z-Node Patricia Trie**（把病态 `0^j 1` 一元分支深度压成精确 `1`）。

---

## 三、实际规约：BK 信息如何在交互中传递与被利用？

为了让 PL 学者彻底看懂“纸面代数”如何变成“一行行运行中的规约”，**Figure 5** 逐一画出了四类最核心交互的线级（wire-level）BK 流动：

![Figure 5. How Bookkeeping Information Flows Through and Drives Actual S8S10 Reduction Rules](./figures/fig5_reduction_bk_propagation_walkthrough.png)

### 1. β-归约（`lam >< app`）——只拼指针，绝不遍历子图（Figure 5A）
当 `lam`（体连线 `w_b`，形参连线 `w_v`）与 `app`（实参连线 `w_a`，返回连线 `w_r`）隔着边 `w_ab` 相撞时：
- 不去修改函数体内的任何节点，仅把 `body ↔ ret` 拼成 `cat(w_b, cat(beta_op, w_r))`，把 `arg ↔ var` 拼成 `cat(w_a, cat(rev(beta_op), w_v))`；
- AG98 中 `beta_op` 只是 1 个 `Shift(m=0, delta=-1)`；Pure-$F^+$ 中执行 **Universal `beta` Dichotomy**（Lean Module 9 `[机证]`）：只做 1 次 $O(1)$ 检查 `eval(w_ab, (0, []))[0] == 0`，决定发射 `del_0 · w_ab` 还是 `lift(w_ab, +1) · del_0`。

### 2. `lam >< dupNeg` 与 `dupPos >< app`——单侧 `Always-Move-Dup` 规范不变性（Figure 5B）
当 `lam` 与 `dupNeg` 隔着复杂的 `POL_MIX` 边 `w_mix` 相撞时，传统做法要把两边都穿过 `w_mix`（做 2 次重求值，还会让 `lam` 被迫背上非整数二进区间）。
- 我们利用**局部规范不变性**（Lean Module 13 `[机证]`）：**永远只让 `dup` 单侧穿过 `w_mix`**！
  1. 只算 **1 次** `iv' = eval_interval(rev(w_mix), iv)`；
  2. 复制出的两个 `lam` 仍保持纯整数槽，**4 条内部交叉连线全为 `Rope::Id`**（零新绳分配！）；
  3. 原始 `w_mix` 仅靠 $O(1)$ `Arc::clone` 挂到外侧两条 `lam` 端口上。
- 仅此一招就让 `uni.blc #500` 吞吐飙升 **`6.27×`**、`#874` 提速 **`4.62×`**！

### 3. `dupPos(a) >< dupNeg(b)`——全引擎唯一真正“消费”BK 做裁决的路口（Figure 5C）
当两个扇迎面相撞时，按**三级瀑布**消耗 BK 信息：
1. **第一级（Layer-0 / Per-Origin 规则 M）**：若 `a.orig_id == b.orig_id` 且该 `orig_id` 从未卷入跨源 `dup_comm`，**根本不看边 `w_ab`**，直接 $O(1)$ 湮灭！
2. **第二级（极化快路径）**：若 `w_ab` 是极化短偏移链且两端都是纯整数区间，直接把整数槽推过偏移栈，做整数相等比较 `s_a' == s_b'`。
3. **第三级（懒惰重路径 `A3-P`）**：调用 `I_a' = eval_interval(w_ab, I_a)`（借助热带包围盒与 `K=8` / Z-Node 局部缓存，流程见下方 Mermaid 图），再用 `BitSlp::interval_rel(I_a', I_b)`（56 比特以内仅 1–3 条位运算指令！）得出三选一拓扑裁决：
   - **`I_a' == I_b`** $\implies$ **湮灭**（释放两扇，直连两对辅端口）；
   - **`I_a' ∩ I_b == ∅`** $\implies$ **交换**（裂变为 $2 \times 2$ 四扇网格，标记两 `orig_id` 跨源）；
   - **`I_a' ⊂ I_b` 或 `I_b ⊂ I_a'`** $\implies$ **二进分裂**（发射精确 1 步 Thompson-$F$ 分裂移位后进入对称规约）。

```mermaid
sequenceDiagram
    participant Net as Active Pair (dupPos a >< dupNeg b)
    participant L0 as Layer-0 / Per-Origin Guard
    participant Eval as eval_interval(w_ab, I_a)
    participant BBox as Tropical BBox (lo, ts, sh)
    participant Cache as Per-Cat K=8 SoA FIFO / Z-Node

    Net->>L0: 检查 a.orig_id == b.orig_id 且未跨源?
    alt 命中零 BK 旁路 (100% EAL / 77% SRT)
        L0-->>Net: 直接 O(1) 湮灭! (0 绳读取, 0 求值)
    else 需要精确区间裁决
        Net->>Eval: 单侧推过 w_ab (Always-Move-Dup)
        Eval->>BBox: 比较 query.slot < node.lo ?
        alt 热带剪枝命中
            BBox-->>Eval: O(1) 跳过整棵子树，原样返回 (slot, bits)
        else 进入 Cat 节点
            Eval->>Cache: 1 条 L1 缓存行扫描 8 个 keys[u64; 8]
            alt 命中 K=8 FIFO (纯只读, 99.5%+ 节点) 或 Z-Node
                Cache-->>Eval: 返回前缀宏 (pop -> push, s_out)
            else 缓存未命中
                Eval->>Eval: 递归穿左子 A -> 再穿右子 B -> 写回局部缓存
            end
            Eval-->>Net: 返回精确二进区间 I_a'
        end
        Net->>Net: BitSlp::interval_rel(I_a', I_b) -> 湮灭 / 交换 / 分裂
    end
```

### 4. 零求值 10-Tag 需求控制 + `ClosedBox` + 1-Bit `solo`（Figure 5D）
- **11 对透明需求控制规则**（`lapp >< {app, frc, nfrcNeg}`、`lam >< frc`、`lam >< nfrcNeg`、`nfrcPos >< dupNeg`、`dupPos >< nfrcNeg` 等，Lean Module 12 `[机证]`）：对任意 `POL_MIX` 的 `w_ab`，**零 Shift、零 Eval 原样透传**！
- **`ClosedBox >< dupNeg`**：$O(1)$ 复制两个盒子，把 `w_ab` 拼到两条外线上（零 `dup_comm`、零求值）。
- **`1-Bit solo` `dupNeg`-`eraNeg` 短路**（Lean Module 13 `[机证]`）：当 `dupNeg.solo == true`（全网无匹配 `DupPos`）且一条辅端口接到 `EraNeg` 时，立刻 $O(1)$ 消去 `dupNeg`，直连存活支路（任意 `POL_MIX` 皆合法）。

---

## 四、工程内存布局：BK 信息在内存中如何逐字节排布？

为了在现代 x86_64 CPU（64 字节 L1 缓存行）上跑出纳秒级每步延迟与零锁多核扩展，我们在 `s8s10_bk_rs_v3`（AG98）与 `ls10_bk_rs_v2`（Pure-$F^+$）中将每一个结构体都按**缓存行与寄存器宽度**精确对齐（全部尺寸经 `std::mem::size_of` 编译期断言验证，见 **Figure 6**）：

![Figure 6. Byte-Exact Memory Layout and Cache-Line Engineering](./figures/fig6_rust_v3_memory_layout_bytes.png)

### 1. 8 字节带标签指针 `BitSlp(u64)`（Figure 6-1）
将二进比特串句柄压成恰好 **1 个 64 位 CPU 寄存器（`#[repr(transparent)]`）**，利用 `Arc<BitNode>` 指针天然 8 字节对齐（低 2 位必为 `00`）腾出低 2 位标签：
- **`01`（内联短串 `1..=56` 比特）**：高 56 位 MSB-first 存比特，位 `[7:2]` 存长度。判等、克隆、`lead_zeros`、`interval_rel` 全部退化为 **1–3 条无分支位运算指令，零堆分配**！
- **`10`（纯零游程 `Zeros(u62)`）**：高 62 位存零长度（单寄存器可表达 $4.6 \times 10^{18}$ 个零！）。
- **`00`**：值为 `0` 表示 `Empty`；非零则是指向 64 字节 `BitNode` 的 `Arc` 裸指针（通过自定义 `Clone`/`Drop` 维护原子引用计数）。

### 2. 核心 Arena 单元与堆节点（精确对齐 64 B L1 缓存行，Figure 6-2）

| 结构体 | 实测字节数 | L1 缓存行占比 | 核心字段排布与工程巧思 |
| :--- | :---: | :---: | :--- |
| `PortId` | **8 B** | 1 寄存器 | `node: u32 (4B) \| slot: u8 \| is_pin: u8 \| pad (2B)` |
| `BitSlp` | **8 B** | 1 寄存器 | `u64` 带标签位域（`Empty \| Inline(56b) \| Zeros(u62) \| Arc<BitNode>`） |
| `DyadicInterval` | **16 B** | 0.25 缓存行 | `(slot: u64, bits: BitSlp)` —— 恰好 2 个寄存器传递！ |
| `Rope` (AG98) / `LSRope` (Pure-$F^+$) | **24 B / 16 B** | — | 内联单移位枚举 `Id \| Shift(InlineShift) \| Node(Arc<...>)`；Pure-$F^+$ 省去 `lo/safe` 仅 16 B |
| **`Layer0Cell`** | **32 B** | **精确 0.5 缓存行** | `[PortId; 3] (24B) + orig_id/TermId (4B) + tag/flags(FLAG_DUP_SOLO)/alive (4B)`；零膨胀容纳 `ClosedBox` 与 `solo`！ |
| **`BitNode`** | **64 B** | **精确 1.0 缓存行** | `left(8) \| right(8) \| len(8) \| lz(8) \| tz(8) \| h1(8) \| h2(8) \| chunk_or_height(8)`；叶节点直存 `1..=64` 比特块 |
| **`GCSafeRope`** | **80 B** *(去 `unf` 后 72 B)* | 1.25 缓存行 | 热带包围盒 `(lo, ts, sh)` `24 B` + 4-kind 载荷 `24 B` + `rev_weak` `8 B` + `cat_cache` `8 B` + 元数据 `16 B` |
| **`Proto61Cell`** (AG98) | **120 B** | `< 2` 缓存行 | `[PortId; 3] (24B) + [Rope; 3] (72B) + DyadicInterval (16B) + meta (8B)` |
| **`LS10Cell`** (Pure-$F^+$) | **104 B** | `1.625` 缓存行 | `[PortId; 3] (24B) + [LSRope; 3] (48B) + DyadicInterval (24B) + meta (8B)` |

### 3. 每 `Cat` 节点 SoA 内联缓存 `CatCache8 = 272 B`（Figure 6-3）
传统 AoS（结构体数组）布局在扫描 8 个缓存槽时会跨 4 条缓存行读取无用的 `pop`/`push`。我们将其重构为 **SoA（数组结构体）布局**：
- **L1 缓存行 #0（精确 64 字节）**：`keys: [u64; 8]`（每个 key 打包 `(rev << 63) | slot`）。查询时 CPU **一次 L1 缓存行加载即可扫完 8 个键**（SIMD 友好，命中率高且纯只读）！
- **L1 缓存行 #1–#3（192 字节）**：`slots: [CacheSlot; 8]`，每个槽恰好 `24 B`（`s_out: 8B | pop: 8B | push: 8B`），仅当 `keys[i]` 匹配时才触碰对应槽。
- **末尾 16 字节**：`8 B` 原子控制字（`lock | count | head`）+ `8 B` `Option<Box<ZNodeTrie>>`（**99.5%+ 的 `Cat` 节点该指针永远为 `None`**，仅极少数热节点懒惰溢出挂载 Z-Node）。

### 4. 严格无环的 `Arc` / `Weak` 生命周期与零泄漏 GC（Figure 6-4）
为何我们的引擎在没有任何全局垃圾回收器（STW GC）、没有全局哈希表的情况下，跑完 **46 亿+ 次交互** 结束后仍严格满足 `live_ropes == 0 && live_bits == 0`？
1. **强引用单向无环**：所有强指针 `Arc<GCSafeRope>` 只向下指向子绳（`Cat → left/right`、`Rev → child`），绝不形成闭环；
2. **弱引用打破反转环**：绳节点 `R` 缓存其逆节点 `Rev(R)` 时只持有 **`Weak<GCSafeRope>`**，而 `Rev(R)` 持有 `Arc<R>`；
3. **迭代析构防栈溢出**：当树深 `depth <= 64` 时零堆分配直接递归 drop（保持热路径极限速度）；当 `depth > 64` 时自动切换 `Vec` 工作栈迭代析构，彻底杜绝 Windows 1 MB 线程栈溢出；
4. **规约期实时回收**：边一旦在 `beta`/`dup_ann`/`era` 中被替换，旧 `Arc` 立即归零释放，实测运行期间即时回收 **`74.7%–100.0%`** 堆内存。

---

## 五、设计权衡速查表（AG98 `Proto 6.1` vs Pure-$F^+$ `LS10`）

| 视角 | AG98 主线 (`s8s10_bk_rs_v3`) | Pure-$F^+$ 极简线 (`ls10_bk_rs_v2`) |
| :--- | :--- | :--- |
| **代数核心** | 偏双射二进区间 + `t-safe` ($m \ge 1$) | 全双射补码二进点 $\Psi$（零 croissant / 零 Branch B） |
| **守卫数量 / 绳句柄** | `12` 条关键守卫 / `24 B` `Rope` / `120 B` Cell | **`6` 条关键守卫 / `16 B` `LSRope` / `104 B` Cell** |
| **`strong-reduction-tests` (1,197)** | **`1,196 / 1,197`** (`6.13 s` 4T, `5.96 ms` EAL) | **`1,196 / 1,197`** (`10.28 s` 4T, `6.34 ms` EAL) |
| **`uni.blc` 1 层 / 2 层塔** | **`1,177 / 1,197`**（反超 Tromp `nf.c`！）/ `33 / 50` (1T) | `1,068 / 1,197` (4T) / **`47 / 50`** (4T) |
| **重度对抗杀手** | `dist_12`、`unsafe_LS(64)+η` 占优；`evo_1034_200k` `432 ms` | **`C2^5` `185 ms`、`G_15_100k` `188 ms`、`evo_cubic(64)+η` `0.74 ms`** |
| **形式化基座** | Lean 4.24.0 Modules 1–8, 10, 11, 13 | Lean 4.24.0 Modules 8–14（全双射、BG 排序、CFP 阿贝尔化） |
