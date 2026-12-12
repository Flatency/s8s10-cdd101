// POPL / ACM SIGPLAN-style Academic Preprint (Gimenez & Moser POPL'16 Aesthetic)
// Compiled with Typst 0.14.2 -> The_Complexity_of_Optimal_Bookkeeping_zh.pdf

#set document(
  title: "The Complexity of Optimal Bookkeeping",
  author: "Candidate 101 Research Program (s8s10-cdd101)",
)

#set page(
  paper: "a4",
  margin: (top: 19mm, bottom: 19mm, left: 15.5mm, right: 15.5mm),
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 7.8pt, fill: luma(105), font: ("Libertinus Serif", "STSong"))
      #grid(
        columns: (1fr, 1fr),
        align(left)[_The Complexity of Optimal Bookkeeping_],
        align(right)[`Candidate 101` (`s8s10-cdd101`) · POPL-Style Preprint],
      )
      #v(-5pt)
      #line(length: 100%, stroke: 0.4pt + luma(195))
    ]
  },
  footer: context {
    set text(size: 8pt, fill: luma(100), font: ("Libertinus Serif", "STSong"))
    align(center)[— #counter(page).display("1") —]
  },
)

#set text(
  font: ("Libertinus Serif", "STSong"),
  size: 8.9pt,
  lang: "zh",
  fill: rgb("#111827"),
)

#set par(
  justify: true,
  leading: 0.62em,
  spacing: 0.64em,
  first-line-indent: 0pt,
)

#show math.equation: set text(font: "New Computer Modern Math", size: 8.8pt)
#show raw.where(block: false): it => box(
  fill: rgb("#F3F4F6"),
  inset: (x: 2.0pt, y: 0pt),
  outset: (y: 1.4pt),
  radius: 1.8pt,
  text(font: "Consolas", size: 7.8pt, fill: rgb("#1F2937"), it),
)

#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  v(0.85em, weak: true)
  set text(font: ("Libertinus Serif", "Microsoft YaHei"), size: 10.5pt, weight: "bold", fill: rgb("#0F172A"))
  block(sticky: true)[
    #it
    #v(-4pt)
    #line(length: 100%, stroke: 0.5pt + rgb("#CBD5E1"))
  ]
  v(0.25em, weak: true)
}

#show heading.where(level: 2): it => {
  v(0.65em, weak: true)
  set text(font: ("Libertinus Serif", "Microsoft YaHei"), size: 9.3pt, weight: "bold", fill: rgb("#1E293B"))
  block(sticky: true, it)
  v(0.18em, weak: true)
}

#show figure.caption: it => {
  set text(size: 8.0pt, fill: rgb("#374151"))
  align(left, block(width: 99%, it))
}

// Crisp POPL-style environments (content-typed titles, unbreakable short boxes)
#let envbox(kind, num, title, accent, bg, body) = block(
  width: 100%,
  breakable: false,
  inset: (left: 7pt, right: 6pt, top: 4.5pt, bottom: 4.5pt),
  fill: bg,
  stroke: (left: 2pt + accent),
  radius: (right: 2pt),
  above: 6pt,
  below: 6pt,
)[
  #text(weight: "bold", fill: accent, font: ("Libertinus Serif", "Microsoft YaHei"))[#kind #num（#title）.] #body
]

#let definition(num, title, body) = envbox("定义", num, title, rgb("#1E4E8C"), rgb("#F8FAFC"), body)
#let theorem(num, title, body) = envbox("定理", num, title, rgb("#9B2C2C"), rgb("#FEF7F7"), body)
#let proposition(num, title, body) = envbox("命题", num, title, rgb("#1F6F50"), rgb("#F5FBF8"), body)
#let corollary(num, title, body) = envbox("推论", num, title, rgb("#925E18"), rgb("#FEFCE8"), body)
#let example(num, title, body) = envbox("例", num, title, rgb("#374151"), rgb("#F9FAFB"), body)

#let proof(title: "证明概要", body) = block(
  width: 100%,
  inset: (left: 2pt, top: 1pt, bottom: 2pt),
  above: 3pt,
  below: 6pt,
)[
  #text(style: "italic", weight: "bold", fill: rgb("#374151"))[#title.] #body #h(1fr) $square$
]

#let tag(label) = {
  let (fg, bg) = if label == "[机证]" {
    (rgb("#166534"), rgb("#DCFCE7"))
  } else if label == "[已证]" {
    (rgb("#1E40AF"), rgb("#DBEAFE"))
  } else if label == "[实测]" {
    (rgb("#0F766E"), rgb("#CCFBF1"))
  } else if label == "[证伪]" {
    (rgb("#991B1B"), rgb("#FEE2E2"))
  } else {
    (rgb("#92400E"), rgb("#FEF3C7"))
  }
  box(
    fill: bg,
    inset: (x: 2.4pt, y: 0.5pt),
    outset: (y: 1pt),
    radius: 2pt,
    text(size: 7.3pt, weight: "bold", fill: fg, font: "Microsoft YaHei", label),
  )
}

// ============================================================================
// TITLE & DUAL-LANGUAGE ABSTRACT HEADER (FULL WIDTH)
// ============================================================================
#align(center)[
  #text(size: 14.8pt, weight: "bold", font: "Libertinus Serif", fill: rgb("#0F172A"))[
    The Complexity of Optimal Bookkeeping:\
    Algebraic Potentials, Deterministic Transport Certificates,\
    and Homogeneous Interaction-Net Execution
  ]
  #v(3pt)
  #text(size: 12.2pt, weight: "bold", font: "Microsoft YaHei", fill: rgb("#1E293B"))[
    最优记账的复杂度：代数势能、确定性传输证书与同构交互网执行
  ]
  #v(5pt)
  #text(size: 9pt, fill: rgb("#374151"))[
    *Candidate 101 Research Program* (`s8s10-cdd101` v2.0) #h(12pt) · #h(12pt) 极化 10 标签交互网 S8S10 最优规约研究技术预印本
  ]
]

#v(5pt)
#line(length: 100%, stroke: 0.7pt + rgb("#1E293B"))
#v(4pt)

#grid(
  columns: (1fr, 1fr),
  gutter: 13pt,
  [
    #set text(size: 8.0pt, lang: "en")
    #set par(leading: 0.54em)
    *Abstract.* Optimal reduction in the untyped $lambda$-calculus (UTLC), introduced by Lévy and realized on interaction nets by Lamping, collapses entire families of redexes into single $beta$-steps at the price of local _bookkeeping_ (BK) deciding whether colliding duplication fans annihilate or commute. While static type-and-size potential methods (notably Gimenez and Moser, POPL 2016) tightly bound sequential and parallel cost for weak, boxed interaction nets, the dynamic cost of local bookkeeping in _strong, box-free_ optimal UTLC nets has remained elusive: eager bookkeeping schemes suffer exponential blowup $Omega(2^(Omega(u)))$ in the number $u$ of structural interactions, whereas pointer-free $O(1)$-word local states are unconditionally impossible.

    We present a unified theoretical, algorithmic, and machine-checked framework (`Candidate 101` / `s8s10-cdd101`) for the complexity of optimal bookkeeping on the polarized 10-tag net *S8S10*. We prove exact sequential physical linearity ($T_"silent" <= 14u$, and $<= 8u$ under lazy placement) via a componentwise-minimal `(4, 6, 21)` potential; decouple Word-RAM cost from local branching rank via a four-component potential $Psi$ and causal charging; fuse `Pure-F+`, tropical bounding boxes, `Pow` orbit jumps, persistent two-ended buffered deques (`BufDeque`), and a deterministic 71-rule zero-slicing `Transport(L, X, Y, R)` certificate kernel (`checkCost <= 8 |dag|`) in zero-dependency Rust (`ls10_bk_rs_v35`), collapsing `SqAltF0F1(5)` ($2.76 times 10^(21)$ b) and `Comm4_Sq(3)` ($2.87 times 10^(47)$ b) below $u^(1.3)$ ($alpha = 1.21$–$1.28$); realize bookkeeping itself as a strictly first-order Layer-1 interaction net (_IN for IN_) separating `Model W3` $subset.neq$ `Pure-Lafont + NUM` $subset.neq$ `Actor-Memo IN4IN`; and back our theory with a standalone 28-module, 31,602-line, 1,321-public-theorem Lean 4.24.0 library (zero `sorry`, zero custom axioms, zero `native_decide`).

    #v(2pt)
    *Keywords:* Interaction Nets, Optimal $lambda$-Reduction, Bookkeeping Complexity, Thompson's Group $F$, Potential Analysis, Persistent Deques, Proof Certificates.
  ],
  [
    #set text(size: 8.1pt, lang: "zh")
    #set par(leading: 0.58em)
    *摘要.* 始于 Lévy 并由 Lamping 在交互网上实现的无类型 $lambda$-演算（UTLC）最优规约，能将同一红式家族合并为单次 $beta$-交互，代价是引入局部*记账（bookkeeping, BK）*在复制扇相撞时裁决湮灭或交换。以 Gimenez 与 Moser（POPL 2016）为代表的静态尺寸与势能方法已为弱规约、带盒交互网给出紧致界定；但在*强规约、无盒*的完整 UTLC 最优交互网上，局部记账的动态复杂度长期未明：急切方案在原生步数 $u$ 上遭遇无条件指数爆炸 $Omega(2^(Omega(u)))$，而无指针常数位宽局部状态在信息论上严格不可能。

    本文系统呈现我们在极化 10 标签交互网 *S8S10* 上建立的统一理论、算法与机械化验证体系（`Candidate 101` / `s8s10-cdd101`）。首先，通过最小势能证书 `(4, 6, 21)` 机证纯 Lafont 物理交互步的严格线性上界（$T_"silent" <= 14u$，`allLAPP` 下 $<= 8u$），并借助四分量 RAM 势能 $Psi$ 与因果记账将总开销与局部最坏分支秩解耦。其次，在零外部依赖原生 Rust 引擎 `ls10_bk_rs_v35` 中融合 `Pure-F+` 全双射流作用、热带包围盒、`Pow` 轨道跳跃、双端缓冲持久化双端队列 `BufDeque` 与 71 条规则的零切片 `Transport(L, X, Y, R)` 证书内核（`checkCost <= 8 |dag|`），在 $2.76 times 10^(21)$ bit 的 `SqAltF0F1(5)` 与 $2.87 times 10^(47)$ bit 的 `Comm4_Sq(3)` 上以零回退、零泄漏将标度指数压至 $alpha = 1.21$–$1.28$，同时全量通过 `1,197/1,197` 强规约测试与 `50/50` 两层 `uni.blc` 塔。再次，构建无第三层元记账的两层同构交互网（“IN for IN”），确立精确硬件原语分离链 `Model W3` $subset.neq$ `纯无 Memo Lafont + NUM` $subset.neq$ `Actor-Memo IN4IN (Model W2)`。最后，给出 `S0→S3` 可观察性–压缩对偶、双重相变、2,029 项 BLC 信息论审计、通信与表示无关下界，以及 28 模块、31,602 行、1,321 条公开定理（总计 1,429 条）的零 `sorry` Lean 4.24.0 机证库。

    #v(2pt)
    *关键词：* 交互网；最优 $lambda$-规约；记账复杂度；Thompson 群 $F$；势能分析；持久化双端队列；传输证书；机械化验证。
  ],
)

#v(3pt)
#block(
  width: 100%,
  fill: rgb("#F8FAFC"),
  stroke: 0.5pt + rgb("#CBD5E1"),
  inset: (x: 8pt, y: 4pt),
  radius: 2pt,
)[
  #set text(size: 7.7pt, fill: rgb("#334155"))
  *证据纪律约定：* #tag("[机证]") Lean 4.24.0 零 `sorry` / 零自定义公理 / 零 `native_decide` 机械化证明；#tag("[已证]") 严格数学定理或结构障碍；#tag("[实测]") 零语义失配与零内存泄漏核验下的可复现实验；#tag("[证伪]") 经显式反例无条件否定；#tag("[开放]") 精确收束的未解理论前沿。
]
#v(4pt)
#line(length: 100%, stroke: 0.7pt + rgb("#1E293B"))
#v(6pt)

// ============================================================================
// MAIN TWO-COLUMN POPL BODY
// ============================================================================
#show: columns.with(2, gutter: 13pt)

= 引言

设想给定一个闭无类型 $lambda$-项 $M$，它在一台配备理想预言机（oracle）的交互网上，经由 $u$ 次原生结构交互（$beta$-归约、扇湮灭、扇交换与擦除）终止于强范式。所谓“理想预言机”，是指每当正向复制扇 `dup+` 与负向汇聚扇 `dup-` 主端口迎面相撞时，预言机都在单位时间内准确告知网络：这两个扇源于同一次共享复制（应当*湮灭*合并），还是源于两次独立复制（应当*交换*穿透）。现在提出一个看似初等、却困扰最优规约研究三十余年的问题：

#block(
  width: 100%,
  inset: (x: 7pt, y: 5pt),
  fill: rgb("#F9FAFB"),
  stroke: (left: 1.8pt + rgb("#334155")),
)[
  _若撤去全局预言机，仅凭严格局部、调度无关的记账信息在运行期自主裁决每一次 `dup+ ⋈ dup-` 碰撞，整个规约过程的真实计算代价是多少？_
]

直觉往往诱使我们给出一个过于简单的答案——要么乐观地以为每次碰撞只需比较一对整数层号、付出 $O(u)$ 的常数税，要么悲观地认为在无类型 $lambda$-演算的高阶自应用面前，记账必然退化为指数代价。*真实的答案是：单看 $u$ 本身并不能决定记账复杂度；它实质上由底层计算模型所允许的共享与记忆化原语严格分层决定。* 表 1 直观对比了三种截然不同的局部记账机制。

#figure(
  placement: top,
  scope: "parent",
  supplement: "表",
  caption: [局部 `dup+ ⋈ dup-` 记账裁决的三态复杂度机制对比],
)[
  #set text(size: 7.8pt)
  #table(
    columns: (1.25fr, 1.35fr, 1.35fr, 1.65fr, 0.85fr),
    inset: (x: 5pt, y: 3.6pt),
    stroke: (x: none, y: 0.4pt + rgb("#CBD5E1")),
    fill: (_, row) => if row == 0 { rgb("#F1F5F9") } else { none },
    [*局部记账机制*], [*代表架构与原语*], [*`EAL` / `Omega` 代价*], [*共享高阶 DAG / 极端对抗项代价*], [*证据状态*],
    [*机制 I：急切 / 一元*], [BOHM、显式 PL 表、$Delta K$-Nets], [`tests_eal` 付 `67.8%` 一元步], [`dist_k` 无条件 $Omega(2^(Omega(u)))$（$12 dot 3^k$ 断点）], [#tag("[已证]") #tag("[实测]")],
    [*机制 II：纯无 Memo Lafont + `NUM`*], [局部二元交互网 + Thompson 前向移位], [`tests_eal` $O(u)$，`Omega(50k)` $O(1)$ 空间], [不同输入穿共享 DAG 必撞墙 $Theta(2^d)$], [#tag("[已证]") #tag("[实测]")],
    [*机制 III：压缩 `Pure-F+` / `Transport` + Actor-Memo*], [`ls10_bk_rs_v35`、融合 `IN4IN` (`Model W2`)], [`tests_eal` 100% 零 BK，`Omega` `4–20` 活格], [实测 $O(u log^c u)$（$alpha = 1.21$–$1.28$ 至 $2.87 times 10^(47)$ bit）], [#tag("[实测]") #tag("[机证]")],
  )
]

这一三分格局揭示了最优记账复杂度的核心张力。早期的 Lamping 算法与 Asperti–Guerrini 括号系统将记账编译为显式一元括号，在极短的纯 $lambda$-项上即可迫使记账步数相对 $u$ 指数膨胀；即便转向分段线性表或哈希驻留森林 DAG，任何在连线时*急切展平（eager normalization）*的方案都会在仅需 $u = 67k+251$ 步的纯 $lambda$-项族 `dist_k` 上遭遇 $12 dot 3^k$ 个语义可观测断点。反之，若彻底禁止指针与局部记忆化（仅允许每个节点持有 $O(1)$ 机器字的局部状态，即 `Model W3`），信息论鸽巢下界又无条件地排除了其对 `Pure-F+` 网的可实现性。

在方法论上，本文深受 Gimenez 与 Moser（POPL 2016）关于交互网复杂度工作的启发。他们通过引入与数据类型、尺寸和调度相耦合的势能函数，为*弱规约、带显式盒（boxed）*的交互网建立了统一的串行步数与并行深度刻画，并在其文末 §9 明确指出：将复杂度分析推进至*“非弱（强）规约、最优串行规约以及并行规约”*是核心未竟方向。本文沿着这一轨迹，针对*强规约、无盒、完整 UTLC*的最优交互网，以动态代数势能、确定性证明证书与两层同构交互网执行回答上述问题。

*全文路线图.* 第 2 节回顾极化交互网、10 标签系统 *S8S10* 与四层复杂度模型，并以 `dist_k` 确立急切记账的指数障碍。第 3 节给出 `Pure-F+` 全双射二进流语义与 `BipolarAF` 吸收融合机，证明串行物理步线性定理（定理 1）与四分量 Word-RAM 势能定理（定理 2）。第 4 节构造 2 状态 3 栈符号 DPDA、热带包围盒、保序 `Pow` 轨道跳跃与双端缓冲持久化双端队列 `BufDeque`，并建立 71 条规则的零切片 `Transport(L, X, Y, R)` 证书内核及其线性校验定理（定理 3），辅以 $2^(60)$ 次共轭幂与中插平方族算例。第 5 节提出两层同构交互网原机（“IN for IN”），证明硬件原语分离定理（定理 4）与 `Omega` 阶梯坍缩。第 6 节汇报跨越真实 BLC 基准、经典杀手、Mechanism B 超长比特族及 2,029 项 BLC 信息论审计的系统实证。第 7 节刻画 `S0→S3` 可达性对偶、双重相变、$Lambda_(<= 2)$ 放置分岔、`PolySatBK` 饱和系统、通信与表示无关下界，以及 28 模块 Lean 4.24.0 机证库。第 8 节对比相关工作，第 9 节精确收束剩余开放问题。

= 交互网、极化 S8S10 与四层复杂度模型

本节给出极化交互网的形式化定义，确立 10 标签系统 *S8S10* 的核心改写规则，并引入贯通全文的四层复杂度模型。

== 极化交互网与 10 标签 S8S10

#definition(1, [极化交互网])[
  一个极化交互网签名由有限符号集 $Sigma$、元数函数 $"ar" : Sigma -> NN$ 以及极性标注 $"pol"_0 (alpha) in {+, -}$（主端口）与 $"pol"_i (alpha) in {+, -}$（$1 <= i <= "ar"(alpha)$，辅端口）组成。交互网 $G = (V, E, partial G)$ 是节点端口间的无向匹配，要求每条内部连线恰连接一个正端口与一个负端口。连接两主端口的连线称为*主动对（active pair）*，记作 $alpha join beta$。改写规则严格局限于主动对替换并保持外部接口 $partial G$ 不变，从而天然具备一步强合流性。
]

在无类型 $lambda$-演算的强 $beta$-规约中，传统 6 标签网（仅含 `lam`, `app`, `dup±`, `era±`）缺乏惰性实参门控：当 `dup+` 穿透尚未被需求驱动的 `Y`-组合子分支时，死代码中的发散红式会被提前激活（实测致 `strong-reduction-tests` 中 `501 / 1,197` 项超时）。因此，我们采用严格 5 正 5 负二分的 10 标签极化交互网 *S8S10*。

#definition(2, [极化 S8S10 签名与主动对规则])[
  S8S10 包含 5 个正主端口标签与 5 个负主端口标签（表 2），共形成 $5 times 5 = 25$ 类极化主动对（含 `dupPos ⋈ dupNeg` 的湮灭 `ANN` 与交换 `COMM` 两分支，合共 26 类原生提交规则族 `C1–C26`）。
]

#figure(
  placement: auto,
  supplement: "表",
  caption: [极化 10 标签 S8S10 符号签名与辅端口极性],
)[
  #set text(size: 7.5pt)
  #table(
    columns: (1.05fr, 0.85fr, 0.72fr, 0.85fr, 0.72fr),
    inset: (x: 3.5pt, y: 3.2pt),
    stroke: (x: none, y: 0.4pt + rgb("#CBD5E1")),
    fill: (_, row) => if row == 0 { rgb("#F1F5F9") } else { none },
    [*功能域*], [*正标签 (`+`)*], [*辅极性*], [*负标签 (`-`)*], [*辅极性*],
    [$lambda$-演算], [`lam`], [`(+, -)`], [`app`], [`(-, +)`],
    [最优共享], [`dupPos`], [`(-, -)`], [`dupNeg`], [`(+, +)`],
    [显式擦除], [`eraPos`], [`()`], [`eraNeg`], [`()`],
    [需求门控], [`lapp`], [`(-, -)`], [`frc`], [`(+)`],
    [强范式], [`nfrcPos`], [`(-)`], [`nfrcNeg`], [`(+)`],
  )
]

#figure(
  placement: top,
  scope: "parent",
  supplement: "图",
  caption: [极化 S8S10 核心主动对改写规则：(a) $beta$-规约仅在 $O(1)$ 内拼接绳指针；(b) `dup+ ⋈ dup-` 依二进点相等性裁决湮灭或交换；(c) `lam ⋈ dup-` 规范不变单侧穿越；(d) 纯 Lafont 降维 `BipolarAF` 显式一元管理者 $M_(plus.minus)$ 吸收融合。],
)[
  #image("figures/fig1_s8s10_rules.svg", width: 98%)
]

图 1 展示了 S8S10 四类最核心的交互规则：图 1(a) 的 `lam ⋈ app` 不遍历函数体子图，仅拼接边上绳指针；图 1(b) 的 `dupPos ⋈ dupNeg` 是全网唯一消费记账信息做拓扑分支的路口——将 $p_a$ 推过边映射 $w_(a b)$，依 $w_(a b) (p_a) = p_b$ 与否选择零新节点湮灭（`ANN`）或 $2 times 2$ 网格交换（`COMM`）；图 1(c) 的 `lam ⋈ dupNeg` 利用局部规范不变性（_Always-Move-Dup_），仅对 `dup` 作单次逆求值 $p' = w_"mix"^(-1) (p)$，使内部 4 条连线全为恒等 `Id` 且零新绳分配；图 1(d) 将边上绳句柄还原为严格无标签边上的显式一元管理者节点 $M_"pure", M_"two"$，架起纯 Lafont 形式语义与融合工程实现之间的桥梁。

== 急切记账的指数障碍

#example(1, [`dist_k` 与急切断点爆炸 #tag("[已证]") #tag("[实测]")])[
  闭 $lambda$-项族 `dist_k` 不含死代码与冗余擦除，在最优交互网上仅需严格线性数量的原生结构步 $u("dist"_k) = 67k + 251$。然而，在每一层递归中，非阿贝尔复制移位与 $beta$-作用域释放反复交错，使单条活跃边上的分段仿射映射积累出 $12 dot 3^k = 2^(Omega(u))$ 个活跃、不安全且语义可观测的分段断点（三进制 Cantor 阶梯；$k = 12$ 时 $u = 1,087$ 步即生 $6,377,292$ 个断点）。因此，任何在连线时急切展平分段线性表、边词或哈希驻留森林 DAG 的方案——即使启用经典 `t-safe` 与 BOHM Branch B——均在 $u$ 上遭遇无条件指数下界 $Omega(2^(Omega(u)))$。
]

== 四层复杂度分解模型

与 Gimenez 与 Moser（POPL 2016）区分抽象步数、串行步数与并行深度相呼应，我们将完整 UTLC 最优规约的成本分解为如图 2(a) 所示的四层传递链。

#definition(3, [四层成本模型])[
  对任意闭 $lambda$-项 $M$（初始网规模 $n = |G_0|$）及任一合法规约轨迹 $tau$：
  (1) *语义共享层 $(n, f)$*，其中 $f$ 为 Lévy 红式家族数（$u_beta <= f$）；
  (2) *原生结构层 $u$*，即 S8S10 10 标签规则的总提交次数（不含记账管理步）；
  (3) *物理交互层 $u + b$*，即在严格无标签边的纯 Lafont 机 `BipolarAF` 上执行 $tau$ 的总主动对步数，其中 $b = T_"silent"$ 为管理者静默吸收步数；
  (4) *Word-RAM 层 $T_"RAM"$ 与并行深度层 $L$*，即在 $O(log(n+u))$-位宽 RAM 上维护压缩记账与裁决碰撞的总操作数，以及非阻塞并发调度下的关键路径长度 $L$。
]

#figure(
  placement: top,
  scope: "parent",
  supplement: "图",
  caption: [(a) 四层复杂度分解模型与四分量 RAM 势能计费通道；(b) 硬件原语严格分离谱系；(c) 局部 `dup+ ⋈ dup-` 裁决三态复杂度对比。],
)[
  #image("figures/fig2_potential_and_cost_hierarchy.svg", width: 98%)
]

= 代数记账与基于势能的物理复杂度

为绕开急切记账的指数壁垒，我们将每条边上的历史记账算子延迟保存为不可变共享 DAG（*绳*，rope），仅在 `dupPos ⋈ dupNeg` 或单侧穿越时按需推过单个查询点。本节建立 `Pure-F+` 全双射代数语义，并证明物理交互步与 Word-RAM 操作数的两条核心势能定理。

== `Pure-F+` 全双射二进流语义与 AG98 模型对比

在嵌套高阶复制下，跨越 `lam` 与 `dup` 生成的层级重排服从 *Thompson 群 $F$* 的非阿贝尔关系 $x_j dot x_i = x_i dot x_(j+1)$（$i < j$）。我们在系统中并行维护并机证了两套精确代数语义：
- *AG98 偏双射二进区间模型（主线 `Proto 6.1`）*：扇状态为二进区间 $I = (s, b) <-> [s + 0.b, s + 0.b + 2^(-|b|))$，边上算子为带安全标记的偏双射 `Shift(m, delta, lo, all_safe, dir)`。该模型支持 $m >= 1$ 的 `t-safe` 折叠，但在极化快路径与非紧负偏移对撞处需要 12 条机证边界守卫（Lean 4 形式化曾直接捕获其中 3 处静默破坏语义的缺失守卫，如反例 `CE4b`）。
- *`Pure-F+` 补码二进点全双射模型（极简线 `LS10`）*：受 Lambdascope 启发，将扇状态规范化为补码二进点。

#definition(4, [`Pure-F+` 规范二进点与移位生成元 #tag("[机证]")])[
  记 $cal(P) = {(s, sigma) in NN times {0,1}^* mid(|) "stripOnes"(sigma) = sigma}$，其中 `"stripOnes"` 剥去末尾连续的 `1`。每个规范点 $(s, sigma)$ 唯一对应实数 $Psi(s, sigma) = s + 0.(sigma dot 1^infinity) in (s, s+1]$。对任意 $m in NN$，基本前向移位 $x_m : cal(P) -> cal(P)$ 及其精确逆 $x_m^(-1)$ 在 $s < m$ 上恒等不变，在 $s >= m$ 上定义为：
  $ x_m (s, sigma) = cases((m, 0 dot sigma) & "if " s = m, (m, 1 dot sigma) & "if " s = m+1, (s-1, sigma) & "if " s >= m+2,) $
  $ x_m^(-1) (s, sigma) = cases((m, sigma') & "if " s = m "," sigma = 0 dot sigma', (m+1, sigma') & "if " s = m "," sigma = 1 dot sigma' "或" epsilon, (s+1, sigma) & "if " s >= m+1.) $
]

在 `LambdascopeFPlusSoundness.lean`（95 条公开定理）中，我们机证了所有 $x_m^(plus.minus 1)$ 皆为 $cal(P)$ 上的*无异常全双射*（零 `Option::None` 失败分支、零 croissant、零 Branch B），关键守卫减半至 6 条，且 `lift(d, R)` 可在 $O(1)$ 内平移整棵共享绳 DAG。同时，$beta$-归约服从机证的*普适 $beta$-二分定理*：仅需 $O(1)$ 检查 $"eval"(w_(a b), (0, epsilon))."slot" =^? 0$ 即可发射 $beta_"op"$，且恒有尾部阈值 $"ts"(beta_"op") >= 2$（`theorem_betaRope_ts_ge_two`）。

== `BipolarAF` 与串行物理步线性势能定理

为证明边标签绳等价于严格无标签边的纯 Lafont 交互网且不引入超线性内部管理步，我们在 `BipolarAF10TagCertificate.lean` 中定义了三角色吸收融合机 `BipolarAF`。

#definition(5, [`BipolarAF` 三角色与势能函数 #tag("[机证]")])[
  物理交互网中的每个单元格必为三类角色之一：原生核心单元 $"core"(tau, arrow(a))$（其中 $arrow(a) in {"false", "true"}^("ar"(tau))$ 记录辅端口局部累积器占用掩码）、单向管理者 $M_"pure"$（承载单向绳段）与双向管理者 $M_"two"$（承载双向合并绳段）。定义全网势能
  $ Phi_"AF" (G) = sum_(v in V(G)) w(v), $
  其中 $w("core"(tau, arrow(a))) = sum_i bb(1)[a_i = "true"]$，$w(M_"pure") = 4$，$w(M_"two") = 6$。改写规则划分为 6 族静默吸收规则 `S1–S6` 与 26 族原生提交规则 `C1–C26`。
]

#theorem(1, [串行物理步复杂度 #tag("[机证]")])[
  对任意初始 10 标签网 $G_0$（规模 $n$）及任意调度的有限规约轨迹（含 $u$ 次原生提交 `C1–C26` 与 $T_"silent"$ 次静默吸收 `S1–S6`），在权组 $(w_"pure", w_"two", "rate") = (4, 6, 21)$ 下恒有：
  1. 每步静默吸收满足 $1 + "born" + Phi_"AF" (G') <= Phi_"AF" (G)$ 且严格降势 $Phi_"AF" (G') + 2 <= Phi_"AF" (G)$；每步原生提交满足 $1 + "born" + Phi_"AF" (G') <= Phi_"AF" (G) + 21$，且 $(4, 6, 21)$ 是满足全部规则不等式的*唯一逐分量最小整数三元组*。
  2. 总物理工作量满足 $W_"total" + Phi_"AF" (G_"end") <= Phi_"AF" (G_0) + 21u$；计入休眠位势能后，对任意应用放置策略皆有
  $ T_"silent" <= 14u, quad "且在全惰性" #raw("allLAPP") "放置下" T_"silent" <= 8u. $
]

#proof[
  证法严格遵循局部单步势能摊还范式（类比 Gimenez 与 Moser 定理 1 的构造）。对 `S1–S6` 逐案检验：单向管理者被核心辅端口吸收时释放权重 $4$、最多点亮 1 位累积器（增势 $<= 1$），净降势 $>= 3$；两个 $M_"pure"$ 相遇融合为单个 $M_"two"$ 时由 $4+4=8$ 降至 $6$，净降势 $2$；其余静默规则均净降势 $>= 2$。对 `C1–C26` 枚举所有极化配对与辅端口累积器掩码，最坏情形（`dupPos ⋈ dupNeg` 交换裂变为 4 扇并释放 4 个新管理者）的势能增量与新生单元数之和不超过 $21$。沿任意有限轨迹望远镜求和即得总工作量上界；将初始绑定树休眠槽位（`lam.1` 计 1 槽、`dupNeg.1/2` 计 2 槽）纳入精细势能后，结合每步静默至少降势 2 即得 $14u$ 与 $8u$ 界。
]

#corollary(1, [无无限静默段 #tag("[机证]")])[
  任意调度下，相邻两次原生提交之间最多发生 $floor(Phi_"AF" (G) slash 2)$ 次静默管理步，系统永不因纯记账管理而活锁。实测在 `strong-reduction-tests` 最难 50 项（累计 170.9 万步）中，实际静默/原生比仅为 `0.506`（`0` 次证书违例）。
]

== 四分量 Word-RAM 势能与有效分支因果记账

定理 1 确立了物理交互步的严格线性性 $u + b = Theta(u)$；在 Word-RAM 模型下，我们还必须刻画每次 `dupPos ⋈ dupNeg` 穿越共享绳 DAG 与记忆化前缀树的摊还代价。在 `RAMPotentialAndEffectiveBranch.lean`（17 条公开定理）中，我们建立了第二层 RAM 感知势能框架。

#definition(6, [四分量 RAM 势能与有效分支总数 #tag("[机证]")])[
  对运行期状态 $S$（交互网、绳 DAG $D$、在途求值栈与局部记忆化缓存），定义非负四分量势能
  $ Psi(S) = Phi_"net" (S) + Phi_"rope" (S) + Phi_"query" (S) + Phi_"memory" (S). $
  记 $B_"eff" (g, Q_g)$ 为 `Cat` 节点 $g$ 的局部记忆化前缀树中实际被命中或冷分裂的有效分支数，并定义全轨迹有效分支总数 $B_"total" (D, Q) = sum_g B_"eff" (g, Q_g)$。
]

#theorem(2, [四分量 RAM 势能与参数化有效分支上界 #tag("[机证]")])[
  设带记忆化的二元求值递归满足精确调用树恒等式 $"calls" = 1 + 2 dot "misses"$，且单次底层绳/比特操作代价受 $"opCost"(N) = c_"op" (floor(log_2(2+N)) + 1)^c$ 约束（$N = n+u$）。则对任意执行轨迹 $tau$：
  1. （势能望远镜界）全轨迹总 Word-RAM 开销满足
  $ sum_(i=0)^(m-1) "RAMCost"_i <= Psi(S_0) \
    + C dot c_"op" (N + B_"total") (floor(log_2(2+N)) + 1)^c. $
  2. （因果记账定理）若存在映射 $"charge" : cal(B) -> {0, dots, u-1}$ 将每条冷分支归责于某次原生步且最大载荷 $max_t "stepLoad" <= K$，则严格有 $B_"total" <= K dot u$，总 RAM 开销受 $Psi(S_0) + C dot c_"op" (1+K) u dot "opCost"(N)$ 控制。
]

#proof[
  静默内部重排步完全由 $Psi$ 的严格下降支付（`theorem_ram_potential_silent_step`）；每次冷未命中在 `Cat` 节点记忆化树中新增恰一条有效分支，使调用总数受 $|Q_"top"| + 2 B_"total"$ 约束。因果记账定理直接由双计数守恒恒等式 $sum_(t=0)^(u-1) "stepLoad"("charge", cal(B), t) = |cal(B)|$ 推出。
]

#corollary(2, [局部最坏分支秩与全局线性成本的严格分离 #tag("[机证]") #tag("[证伪]")])[
  早期分析曾试图通过一致界定每个节点的局部复合分支秩 $max_g "cBr"(g) <= B$ 来推导全局界。我们在 `RAMPotentialAndEffectiveBranch.lean` 中机证了双向分离：单纯的 $sum_g "cBr"(g) = O(log N)$ 不足以阻止指数级叶数 #tag("[证伪]")；反之，存在显式轨迹族使 $max_g "cBr"(g) = k -> infinity$（突破任意常数界），却仍满足 $max_t "stepLoad" <= 1$、$B_"total" = u$ 与近线性总 RAM 成本。
]

实测在全部 119 组 UTLC 基准上均有 $B_"total" slash u <= 8.12$ 与 $B_"total" slash N_"rope" < 3.0$；如何将指数长比特串上的单次操作代价 $"opCost"(N)$ 压回常数或多项式对数，则是第 4 节的核心任务。

= 压缩求值、持久化双端队列与 `Transport` 证书内核

即使 $B_"total" = O(u)$，无类型 $lambda$-演算仍能在数千原生步内构造出长达 $10^(13)$ 至 $10^(47)$ 比特的二进坐标。本节通过恒定状态自动机、热带包围盒、双端缓冲持久化双端队列与零切片 `Transport` 证书内核逐一化解这些瓶颈。

== 有限生成性与 2 状态 3 栈符号单向 DPDA

#proposition(1, [有限生成与恒定状态 DPDA 刻画 #tag("[机证]")])[
  在 `BKAlgebraBounds.lean`（38 条公开定理）中我们机证：
  (1) 借助 Thompson 共轭恒等式 $x_(m+1) = x_0 dot x_m dot x_0^(-1)$（$m >= 1$），任意 `LSRope` 皆可无损编译为四生成元字母表 ${x_0, x_0^(-1), x_1, x_1^(-1)}$ 上的字；
  (2) 将规范二进点 $(s, sigma)$ 编码为 $s$ 个 `#` 后接 $sigma$ 的栈串，则每个生成元的作用均可由一台仅有 *2 个有限状态与 3 个栈符号 `{s0, s1, sHash}`* 的单向确定性下推自动机（零无界整数算术）精确模拟（`dpdaRun_eq_evalWord4`）。
]

== 热带包围盒、保序 `Pow` 轨道跳跃与 `BufDeque`

#definition(7, [热带包围盒半环与保序轨道跳跃 #tag("[机证]")])[
  为每棵绳子树 $R$ 赋予 3 元热带（$min$-$max$-plus）同态摘要 $"BBox"(R) = ("lo", "ts", "sh") in NN times NN times ZZ$：对 $s < "lo"$ 有 $R(s, sigma) = (s, sigma)$（整棵子树在 1 条比较指令内跳过）；对 $s >= "ts"$ 有 $R(s, sigma) = (s + "sh", sigma)$。复合运算在 $O(1)$ 内完成：
  $ "lo"(A dot B) = min("lo"_A, "lo"_B - "sh"_A), \
    "ts"(A dot B) = max("ts"_A, "ts"_B - "sh"_A), \
    "sh"(A dot B) = "sh"_A + "sh"_B. $
  同时，因 Thompson 群 $F$ 保序作用于 $(0, infinity)$，任意 $R in F$ 皆无非平凡有限阶周期（`ropePow_no_nontrivial_cycle`）。当周期性高阶递归（*Mechanism A*，如 `RC2^40` 与 `MultiQuery`）生成幂次节点 $"Pow"(R, e)$ 时，保序轨道跳跃在 $O(log e)$ 内直接跨过 $e = 2^(36)$ 次重复复合。
]

当程序进入 *Mechanism B*（由至少两个非对易 Rank-2 算子反复平方生成的非周期树，如 `SqAltF0F1` 与 `Comm4_Sq`）时，除了非周期比特串的确定性判等（此前占总开销 `91.5%`），剩余 `71.3%` 的开销集中于对不平衡 `CAT` 左脊反复执行短前缀弹出 `drop(k <= 20)`。

#definition(8, [双端缓冲持久化双端队列 `BufDeque` #tag("[机证]") #tag("[实测]")])[
  在 `ls10_bk_rs_v35` 中，我们将 `BitSlp` 内部长度升级为精确 `U256/I256`（支持至 $2^(256)-1 approx 1.15 times 10^(77)$ bit），对外仍保持 1 个 64 位寄存器句柄 `BitSlp(u64) = 8 B`，并引入三段式节点结构（图 3(b)）：
  - *`HeadBuf`（1..64 bit 左缓冲）与 `TailBuf`（1..64 bit 右缓冲）*：缓存串两端边界块，使 `dropFront(k <= 20)` 与尾部拼接在严格 *$O(1)$ 内完成而不触碰内部脊柱*；
  - *`DequeCons` + 单所有权 `SharedCat` / `AvlCat`*：对共享节点（`Arc::strong_count > 1`）保留 DAG 共享不作破坏性旋转，配合 `Weak<BitNode>` 缓存与几何倍增弱表 GC 确保零泄漏。
  `BidirectionalApartAndDeque.lean`（156 条定理）完整机证了 `BufDeque` 满缓冲 $O(1)$ 头弹出及其与 `Transport` 重叠判等的等价性。
]

#figure(
  placement: top,
  scope: "parent",
  supplement: "图",
  caption: [(a) 零切片共归纳 `Transport(L, X, Y, R)` 证书内核（71 条机证规则）、$2^(60)$ 次共轭幂与中插平方族 $O(k)$ 构造；(b) 消除 `71.3%` 左脊下降税的双端缓冲持久化双端队列 `BufDeque`。],
)[
  #image("figures/fig3_transport_and_deque.svg", width: 98%)
]

== 零切片 `Transport` 证书内核与线性校验定理

在一般字母表 $S_0 = {"bit", "concat", "equal"}$ 上，若存在不依赖 $log N$ 的确定性 $O(log^c |D|)$ 动态判等算法，即刻推出突破三十年开放难题的静态 `SLP-EQ` $tilde(O)(|G|)$ 算法 #tag("[已证]")。然而，在 $lambda$-可达的 Mechanism B 轨迹中，待判等的巨串并非黑盒 SLP，而是带有界边界缓冲的自相似复制。

我们在 `TransportCertKernel.lean`（3,715 行，160 条公开定理）中形式化了一套包含 8 类带类型判断（`WordEq`, `GroupEq`, `IntervalEq`, `PointEq`, 四边 `Transport(L, X, Y, R)` 即 $L dot X = Y dot R$, 三边 `Transport3`, `LocalTransport`, `MapsInto`）的可执行代数证明系统，并机证了严格向下蕴含链 $"WordEq" => "GroupEq" => "IntervalEq" => "PointEq"$ 及其全套不可逆反例。

#theorem(3, [`Transport` 证书内核可靠性与线性校验复杂度 #tag("[机证]")])[
  设 `CertDAG` 是由哈希驻留表达式池 `ExprPool` 与至多 71 条推理规则（含 `REFL`, `SYM`, `TRANS`, `CONCAT`, `POWER`, `TRANSPORT_MUL`, `TRANSPORT_POW`, `TRANSPORT_COMPOSE`, `CONJUGATE_POW`, `THOMPSON_SHIFT`, `OMEGA_STAIRCASE_COLLAPSE`, `LOCAL_TRANSPORT_POW`）构成的有向无环证明图，`checkCertDAG : CertDAG -> Bool` 与 `checkCost : CertDAG -> Nat` 为可执行确定性校验器与 RAM 步数计费器。则：
  1. （可靠性 `checkCertDAG_sound`）若 `checkCertDAG dag = true`，则 `dag` 中每一步判断在 `Pure-F+` 语义中皆严格成立；
  2. （线性校验成本 `checkCertDAG_cost_linear`）校验代价完全独立于展开比特长度 $2^m$，且严格满足
  $ "checkCost"("dag") <= 8 dot |"dag"|. $
]

#proof[
  表达式池按整数索引 $O(1)$ 引用而不展开字；每条规则仅做至多 8 次索引比对或带符号偏移算术核查。对 `dag` 的数组前缀作数学归纳，结合 71 条局部规则在自由幺半群与 Thompson-$F$ 作用下的语义保持性即证。
]

#example(2, [$2^(60)$ 次共轭幂与中插平方族的紧凑证书 #tag("[机证]")])[
  (1) *共轭幂跳（`CONJUGATE_POW`）*：恒等式 $(u dot v)^(2^(60)) dot u = u dot (v dot u)^(2^(60))$ 展开长度超过 $10^(19)$ bit，在 `TransportCertKernel.lean` 中由一个 *$O(1)$ 步显式 `CertDAG`* 经纯内核 `decide`（零公理、零 `native_decide`）瞬时证毕。
  (2) *中插平方族（`Comm4_Sq` / `SqAltF0F1` 核心递推）*：对 $A_(i+1) = A_i C_i A_i$ 与 $B_(i+1) = B_i D_i B_i$（图 3(a)，展开长度 $|A_k| = 2^(k+1)-1 >= 2^k$），每层仅需 3 次 `TRANSPORT_COMPOSE` 即可将缓冲沿 $A_i -> C_i -> A_i$ 零切片滑移至右端。我们机证存在长度严格为 *$7 + 12k = O(k)$* 的 `CertDAG` 证明 $L_k A_k = B_k R_k$。
]

在 `ls10_bk_rs_v35` 中，零切片 `verify_overlap`（以 `I256` 偏移穿越所有节点类型、零切片分配）配合并查集规范化，使全部 Mechanism B 基准达成 `trans_fb == 0`；在 200 次恶意伪造的 128-bit Karp–Rabin 哈希碰撞攻击下取得 *`0 / 200` 误报*。

= 两层同构执行（“IN for IN”）与并行并发

交互网的核心魅力在于细粒度无锁并行（恰如 Gimenez 与 Moser §§5–6 所研究的并行深度）。若每次 `dupPos ⋈ dupNeg` 碰撞都需暂停整张网去调用外部顺序 CPU，并行同构性便会丧失。本节提出并分析两层同构交互网架构（*“IN for IN”*）：用交互网本身来计算交互网的记账。

== 零第三层 Meta-Meta-BK 与非阻塞 `WaitPair`

用交互网计算记账并不会陷入无穷元递归。原因在于：Layer 0 规约的是高阶无类型 $lambda$-演算，需要裁决高阶扇碰撞；而记账求值本身（命题 1 的 2 状态 DPDA、热带包围盒比较、Thompson 移位折叠与零切片重叠校验）是*严格一阶、零高阶复制且强正规化终止*的计算。

#figure(
  placement: top,
  scope: "parent",
  supplement: "图",
  caption: [两层同构 S8S10-IN4IN 执行架构：Layer 0 以非阻塞 `WaitPair` 仅挂起碰撞扇对，其余红对全并行推进；Layer 1 为严格一阶强正规化 BK 元网，零第三层 Meta-Meta-BK。],
)[
  #image("figures/fig4_in4in_architecture.svg", width: 98%)
]

如图 4 所示，统一融合架构 `IN4IN` 由共用同一套主端口主动对改写织物的两层构成：
- *Layer 0（UTLC S8S10 网 + 非阻塞 `WaitPair`）*：绝大多数交互全并行自由推进；仅当一对需重路径裁决的 `dupPos ⋈ dupNeg` 相撞时，局部替换为挂起单元 `WaitPair(w_ab, p_a, p_b)` 向 Layer 1 发射查询，其余红对继续并发执行（实测最高同时达 *`13,120` 步在途规约* 与 *`132` 个并行红对*）。
- *Layer 1（严格一阶强正规化 BK 元网）*：集成（1）`NUM` 算术移位与线性移动语义（消除 `73%` 临时 `ERA`）；（2）Thompson 前向移位阶梯折叠；（3）IO 组合子多对一 `MemoCell`（`ERA` 引用计数零泄漏回收）；（4）一阶零切片 `TransportLCP`。

== 硬件原语严格分离定理与 `Omega` 阶梯坍缩

#theorem(4, [硬件原语严格分离谱系 #tag("[机证]") #tag("[已证]") #tag("[实测]")])[
  以在全部核心基准上达到多项式对数记账交互步 $O(u "polylog" u)$ 为准则，严格局部交互网执行模型满足真包含分离链（图 2(b)）：
  $ "Model W3" subset.neq "Pure Memo-Free Lafont + NUM" \
    subset.neq "Actor-Memo IN4IN (Model W2)". $
]

#proof[
  (1) `SnapshotCutWidthBounds.lean` 无条件机证了无指针 $O(1)$-字模型 `Model W3` 在 `Pure-F+` 网上的表示无关鸽巢不可能性；而 100% 纯无 Memo 的二元 Lafont + `NUM` 原型（`1,071/1,071` 零失配）已在 `tests_eal`（`8.50 L1/u`）、随机闭项（`3.74 L1/u`）与 `Omega(50k)`（`max_live = 58`，严格 $O(1)$ 空间）上实现线性 $O(u)$。
  (2) 在纯无 Memo Lafont 网上，当深度 $d$ 的共享绳 DAG 被不同输入 $x_1 != x_2$ 反复穿透时，一阶复制扇必将其展开重算，迫使 `RC2^k` 付 $Theta(2^k)$、`MultiQuery(k)` 付 $Theta(k dot 2^k)$、`unsafe_LS_btree(k)` 付 $Theta(3.35^k)$，并在 `dist_k`、`SqAltF0F1` 与 `Comm4_Sq` 上指数爆炸。引入多对一 IO 组合子 `MemoCell` 后，全部 10 族压入 $L_1 slash (u log_2^2 u) in [0.16, 3.45]$，且满足 `106/106` 锁步、`95/95` 读回、`60/60` 十调度合流与 `108/108` 零泄漏。
]

#proposition(2, [Thompson 前向移位阶梯坍缩 #tag("[机证]") #tag("[实测]")])[
  利用 `TransportCertKernel.lean` 机证的恒等式 $x_2^(-k) dot x_0^(-1) = x_0^(-1) dot x_1^(-k)$ 与 $"lift"(1, w_k^(-1)) dot x_0^(-1) dot w_k = x_1^k dot x_0^(-(k+1))$，将纯 Lafont 线的阶梯折叠规则合入融合版 `Actor-Memo IN4IN` 后，`Omega(50k)` 的活跃 `MemoCell` 数量坍缩 *`2,084×`* 至严格常数 *`20` 活格*（`max_L0 = 12, max_L1 = 8, L1/u = 27.83`），并在全部 10 个家族上再减步数 `-13%` 至 `-34.4%`。
]

= 案例研究与实证评估

效仿 Gimenez 与 Moser 第 7 节以具体高阶程序检验理论框架的传统，本节呈现四套原生引擎与原型在真实程序、经典杀手、Mechanism B 超长比特族及 2,029 项 BLC 语料上的实测评估。所有 Rust 引擎均为零外部依赖、零警告，且每次运行均验证 `live_ropes == 0 && live_bits == 0` 与精确 $alpha$-等价。

== 真实世界 BLC 基准与自解释器塔

表 3 汇总各引擎在 `strong-reduction-tests`（1,197 项，含 532 项 `tests_eal`）与 Tromp 232-bit 自解释器 `uni.blc` 一层/两层塔上的表现 #tag("[实测]")。

#figure(
  placement: top,
  scope: "parent",
  supplement: "表",
  caption: [真实世界 BLC 基准、`uni.blc` 自解释器塔与 `Omega_100k` 跨引擎实测对比 #tag("[实测]")],
)[
  #set text(size: 7.7pt)
  #table(
    columns: (1.45fr, 1.38fr, 1.12fr, 1.02fr, 0.96fr, 1.02fr),
    inset: (x: 4.5pt, y: 3.5pt),
    stroke: (x: none, y: 0.4pt + rgb("#CBD5E1")),
    fill: (_, row) => if row == 0 { rgb("#F1F5F9") } else { none },
    [*引擎 / 规约器*], [*`tests` (1,197) 1T / 4T*], [*`tests_eal` (532)*], [*`uni.blc` 1 层*], [*`uni.blc` 2 层 (50)*], [*`Omega_100k` 活格*],
    [*`Pure-F+` `ls10_bk_rs_v35`*], [*`1,196` (`13.60 s`)*\ *`1,197` (`19.98 s`)*], [*`532` (`6.36 ms`)*], [`1,114` _(v2.1 4T)_], [*`50/50` (`7.18 s`)*], [*`8`* ($O(1)$)],
    [*AG98 `ag98_proto61_rs`*], [*`1,196` (`11.03 s`)*], [*`532` (`5.77 ms`, L0)*], [*`1,174–1,177`*\ _(超 `nf.c`)_], [`35/50` _(1T)_], [*`4`* ($O(1)$)],
    [*融合版 `IN4IN`*], [`106/106` 锁步\ `60/60` 十调度], [`40/40`\ (`15.3 L1/u`)], [—], [—], [*`12` L0 / `8` L1*\ *`20` Memo*],
    [*$Delta K$-Nets (Rust 基线)*], [`1,196` (`17.50 s`)\ (`68.8%` 一元)], [`532` (`10 ms`)\ (`67.8%` 一元)], [—], [—], [`12` (`0` 一元)],
  )
]

三项观察尤为清晰：第一，依靠静态 `orig_id` Layer-0 旁路（Theorem D1），`tests_eal` 532 项在仅 `32 B` 的 `Layer0Cell` 上以 `5.77–6.36 ms` 零记账完成；第二，结合 `ClosedBox` 与 1-Bit `solo` 短路，AG98 主线在 `uni.blc` 1 层塔上以 `1,174–1,177 / 1,197` 反超 Tromp `nf.c`（`1,170 / 1,197`），而 `Pure-F+` 在 2 层塔上以 `6.43–7.18 s` 达成 *`50 / 50`（100%）*；第三，`Omega_100k` 上两套原生引擎仅维持 `4` 与 `8` 个活单元，优于 $Delta K$-Nets 的 `12` 单元。

== 经典杀手与 Mechanism B 超长比特标度坍缩

在 Mechanism A 杀手上，`ls10_bk_rs_v35`（Tarjan `rc == 1` 路径压缩 + `hf_wide` 符号区间宏 + `Pow` 轨道跳跃）将 `dist_12` 压至 *`1.54 ms`*，`RC2^40_NOT_C2g` 压至 *`0.316 ms`*（AG98）/ *`3.82 ms`*（`Pure-F+`），`MultiQuery(24)` 压至 *`2.55 ms`*，`unsafe_LS_btree(40)` 压至 *`13.73 ms`*，`evo_1034_200k` 压至 *`516.4 ms`*（$alpha = 1.14$）；而 $Delta K$-Nets 在 `dist_5`（$Theta(9^k)$）、`LS_btree(8)` 与 `C2^4` 上即全部超时。

在最具挑战性的 *Mechanism B* 上，表 4 与图 5(a) 展示了 `ls10_bk_rs_v35`（`BufDeque` + `U256/I256` + 零切片 `Transport`）相较前代 `v3`（`tarjan=Halving`）的标度坍缩 #tag("[实测]")：`SqAltF0F1(1..5)` 的最小二乘指数由 $alpha = 2.6688$ 降至 *$alpha = 1.2139$*（$R^2 = 0.9997$），且 $T_"BK" slash (u log_2^2 u)$ 跨 5 级（$87 -> 2.76 times 10^(21)$ bit）严格单调递减（`1.171 → 0.869`）；超越 `u128::MAX` 的 `Comm4_Sq(3)`（$2.87 times 10^(47)$ bit）在 *`3.83 s`*（`t=none` 为 `3.61 s`）内以 `tFb = 0`、`deqR = 0` 零误差停机，指数由 `2.9827` 降至 *$alpha = 1.2751$*。

#figure(
  placement: top,
  scope: "parent",
  supplement: "表",
  caption: [Mechanism B 旗舰杀手在 `ls10_bk_rs_v35` vs. `v3`（默认 `tarjan=Halving`）上的完整实测轨迹 #tag("[实测]")],
)[
  #set text(size: 7.45pt)
  #table(
    columns: (1.20fr, 0.56fr, 1.38fr, 0.84fr, 0.66fr, 0.64fr, 0.80fr, 0.34fr, 1.05fr),
    inset: (x: 3.3pt, y: 3.1pt),
    stroke: (x: none, y: 0.4pt + rgb("#CBD5E1")),
    fill: (_, row) => if row == 0 { rgb("#F1F5F9") } else if row == 5 or row == 8 { rgb("#ECFDF5") } else { none },
    [*基准*], [*$u$*], [*`v3` (`Halv` / `None`)*], [*`v3.5` 耗时*], [*加速比*], [*`T_BK/u`*], [*`T/(u log²u)`*], [*`tFb`*], [*精确最大比特长*],
    [`SqAltF0F1(1)`], [143], [`0.35 / 0.36 ms`], [`0.296 ms`], [`1.18×`], [`60.03`], [`1.171`], [`0`], [`87`],
    [`SqAltF0F1(2)`], [445], [`1.72 / 2.66 ms`], [`1.217 ms`], [`1.41×`], [`84.67`], [`1.094`], [`0`], [`3,612`],
    [`SqAltF0F1(3)`], [1,419], [`43.06 / 26.06 ms`], [`5.685 ms`], [`7.57×`], [`106.27`], [`0.969`], [`0`], [`2,193,628`],
    [*`SqAltF0F1(4)`*], [4,889], [`18,927 / 2,603 ms`], [*`23.01 ms`*], [*`822.7×`*], [*`134.44`*], [*`0.895`*], [*`0`*], [`3.10 × 10¹¹`],
    [*`SqAltF0F1(5)`*], [17,959], [_OOT / `u64` 溢出_], [*`125.07 ms`*], [*$infinity$*], [*`173.60`*], [*`0.869`*], [*`0`*], [*`2.76 × 10²¹`*],
    [`Comm4_Sq(1)`], [561], [`3.06 / 2.97 ms`], [`1.649 ms`], [`1.86×`], [`75.25`], [`0.902`], [`0`], [`9,364`],
    [*`Comm4_Sq(2)`*], [6,735], [`18,209 / 8,502 ms`], [*`34.36 ms`*], [*`529.9×`*], [*`130.28`*], [*`0.806`*], [*`0`*], [`1.31 × 10¹³`],
    [*`Comm4_Sq(3)`*], [98,337], [_不可能 (`> u128`)_], [*`3,827 ms`*], [*$infinity$*], [*`310.66`*], [*`1.129`*], [*`0`*], [*`2.87 × 10⁴⁷`*],
  )
]

#figure(
  placement: top,
  scope: "parent",
  supplement: "图",
  caption: [(a) Mechanism B 双对数标度坍缩（`v3` $alpha = 2.67$ / $2.98$ 坍缩至 `v3.5` $alpha = 1.21$ / $1.28$，紧贴 $u log_2^2 u$ 曲线）；(b) 7 阶语言分层上的双重相变定位（相变 I：机制 A 启于 Rung 4→5；相变 II：机制 B 启于 Rung 5→6 Rank-2 System F）。],
)[
  #image("figures/fig5_mechanism_b_scaling.svg", width: 98%)
]

== 2,029 项 BLC 信息论审计

在 6 个分层共 *2,029 个闭 BLC 程序*（含 532 项 `tests_eal`、665 项 `tests_non_eal`、58 项对抗项、60 项 `uni.blc` 塔、570 项精确二维 DP 均匀采样随机闭项 $L_"BLC" in [20, 400]$ 及 144 项无 $K$-擦除相关随机对照）上剥离编译开销与范式回读税（如 `C2^4` 回读税达规约记账的 $684 times$），我们测得四项强定量规律 #tag("[实测]")：
1. *辛普森悖论反转*：原始 $L_"BLC"$ 与 $T_"BK"^"red" slash u$ 呈正相关（$rho_s = +0.5886$），全由步数 $log_2 u$ 混杂所致（$rho_s = +0.7183$）。控 $log_2 u$ 后，*$L_"BLC"$ 翻转为强负相关*（$rho_"partial" = -0.3539$），放大率 $gamma = log_2(2+u) slash L_"BLC"$ 翻转为强正相关（控 $L_"BLC"$ 达 $+0.5593$）。
2. *关键反转（The Crucial Flip）*：同一低柯氏复杂度在显式一元 Lambdascope 上引发灾难（`88.9%` 硬非 EAL 与 `63.8%` 对抗项撞 60k 上限），在压缩 `Pure-F+` 上却反成压缩天花板（`Comm4_Sq(2)` $1.31 times 10^(13)$ bit 压至 $|cal(T)| slash u = 1.992$，压缩比 $9.74 times 10^8 times$）。
3. *高熵即 EAL*：均匀随机闭项 `99.0%` 停机、`83.2%` 零 BK 完成（中位数 `0.00/u`，最大 `4.99`）；无 $K$-擦除对照仍有 `76.3%` 零 BK 完成（最大 `3.26`）。高熵破坏了深度非对易记账所需的相干自组合。
4. *证伪 STLC 类型阶单调性* #tag("[证伪]")：`is_stlc` 是极陡峭的二元边界（`tests_eal` 100% vs. `tests_non_eal` 0.6%，$rho_s = -0.7075$），但 STLC 内部主类型阶与记账无关（$rho_s = -0.0648, p = 0.113$），真正主导者是非线性绑定嵌套深度 `nonlin_nesting_depth`（$rho_s = +0.6488$）。

= 可达性边界、下界与机械化形式验证

本节回答为何一般 Thompson-$F$ 直线程序（如 `BFLW_QBF`）触发 $B_"total" = Omega(2^n)$ 指数分支而闭 $lambda$-项始终停留在 $"cBr" <= 2$，并汇报通信/表示无关下界及 28 模块 Lean 4.24.0 总库。

== `S0→S3` 可观察性–压缩对偶与双重相变

#theorem(5, [`S0→S3` 可观察性–压缩对偶 #tag("[已证]") #tag("[实测]")])[
  从一般二进制 SLP（`S0`）到 `Pure-F+` 历史绳（`S1`）的编译零膨胀（$|R_G| = |G|+1$，20/20 逐比特一致）。真正的壁垒位于 `S1 → S2/S3`（$lambda$-可达性），呈严格二分：
  1. （不可观测规范压缩）闭 $lambda$-项能以 $u = 5|G|+O(1)$ 步将展开长 $N = 2^(Theta(|G|))$ 的 SLP 压进单边（`E_I4I5` 在 `TM(10)` 上以 $u=144$ 步生出展开长 `47,094` 的边），*当且仅当*使用 $beta$-等价恒等组合子（`dc = 0`）；由机证规范不变性 `theorem_same_nf_gauge_invariance`，该边对扇碰撞完全不可观测（等价类数 `1`）。
  2. （可观测展开税）一旦比特串用于可观测计算（`E_lin_dlist`, `E_F0F1`, `lam_QBF`），网必付 $u = Omega(N)$ 原生展开步（`Fib`: $10N+10$；`TM`: $20N+19$；`lam_QBF(2..5)`: `156 → 1,242`），将内部求值摊平至 $B_"total" slash u = O(1)$。
]

同时，针对启发式假设 `F01_cpt_eval == 0`，我们以最小闭项 `M1_Bb68_nested_C2`（$u=108$，1 次内部活跃移动）与 `M3_Bb68_SqAlt(1..3)` 诚实将其 #tag("[证伪]")；但在全部 `229/229` 项红队攻击中，`BFLW` 指数放大仍被*四支柱障碍*（`ts(w_beta) >= 2` 外壳不可嵌套、`Same-NF` 规范结果刚性、`Kirchhoff H^1 = 0 + F4` 配对耦合、`Way-1` 展开税）封锁（`f01_cBr = 1` 恒定，全局 `max_cBr <= 2`）。

在类型系统维度（图 5(b)），100% 停机自传递 `fix` 阶梯定位了精确的*双重相变*：*相变 I*（Rung 4→5）由 `STLC_k + first_order_fix`（线性深度 $6n+1$）跃入 `STLC_k + higher_order_fix`（`RC2^k` 指数深度 $2^(Theta(u))$，开启 Mechanism A，`|T| = 0`）；*相变 II*（Rung 5→6）由零自应用的 *Rank-2 System F* 配合 $>= 2$ 个非对易算子 `F0/F1` 平方触发（`|T| = 2 → 13,416`，开启 Mechanism B）。

== $Lambda_(<= 2)$ 放置分岔与三支柱饱和 `PolySatBK`

对单调追加历史模型 `FrontCopyFanHistory` 在二元扇出片段 $Lambda_(<= 2)$ 上的 600 余次锁步审计揭示锋利的两极相变：
- *纯惰性 `allLAPP` 放置*：`> 30,000` 次碰撞 *`0` 误差* #tag("[实测]")——`dupPos ⋈ app` 从未触发（`dup_app == 0`），`Pure-F+` 双向 `rev` 抵消恒为 `0`（代价是原生步膨胀 `10×–60×`）。
- *标准最优共享 `allAPP` 放置* #tag("[证伪]")：即使在 `RC2^3 = C2 (C2 C2)`（仅 48 步）上，第 24 步 `dupPos ⋈ app` 翻转正向扇极性并与 `rev` 抵消耦合，使单调历史假阴性并引发无限扇爆炸；`L_C2^4` 第 84 步更出现 `Apart`-on-`ANN` 反例，印证完整最优共享必须采用双向可逆群结构。

在此基础上，100% 确定性、零随机、零展开、零 Jeż 的三支柱饱和引擎 *`PolySatBK`*（因果 `Piece` + `PushTransport` Horn 规则）在 75 个 UTLC 基准上实现 *`30,564 / 30,564`（`100.00%`）* 零缺口覆盖，闭包亚平方 $|"Cl"| ~ N^(1.00..1.81)$（`Comm4_Sq` 步数 $~ N^(1.39)$），而阴性对照 `BFLW_QBF` 每 +1 变量暴涨 `2.3×–3.6×`。

== 通信复杂度与表示无关 `Model W3` 下界

#theorem(6, [通信复杂度与表示无关快照下界 #tag("[机证]") #tag("[已证]") #tag("[证伪]")])[
  1. （单碰撞 `DISJ_1` 不可能 #tag("[机证]")）任意等式、群陪集等式或双射边权单次碰撞均因传递性无法计算 `DISJ_1`（`bijective_dup_collision_not_disj1`）。
  2. （窄割集三级通信壁垒 #tag("[机证]") + #tag("[已证]")）单向确定性割集归约自闭 $lambda$-项 `Tuple-EQ_k`（$Omega(u)$ bit）；单向随机割集归约自 `Tree-INDEX_k`（仅 $O(log k)$ $beta$-步，$Omega(k)$ bit）；双向交互随机割集归约自交换子刻画 $[A(x), B(y)] = "id" <=> x inter y = emptyset$ 与 `Tuple-DISJ_k`（$Omega(u)$ bit）。同时机证*规范不变性壁垒*：闭 $lambda$-项 1-线割面传递 $k$ bit 语义信息必付 $u_"cross" = Theta(k)$ 无色结构交互。
  3. （表示无关 `Model W3` #tag("[机证]") + #tag("[证伪]")）`SnapshotCutWidthBounds.lean` 摆脱显式长度前提，无条件机证 `Pure-F+` 网单线 `Model W3` 不可能性；对闭 $lambda$-项构造 `HyperPermMulti_k` 与 `SwapPairs_k` #tag("[证伪]") 无色拓扑刚性（同无色拓扑靠 BK 权载 $k! slash 2^k$ 状态），并机证单线 Thompson-$F$ 保序性禁止非恒等置换。
]

== 28 模块零 `sorry` Lean 4.24.0 形式化总库

全库共 *28 模块、31,602 行、1,321 条公开定理（总计 1,429 条）*，零 Mathlib（`27` 独立模块 + `1` 上游桥接模块 `RAMCostCertificate.lean`），离线一键全编 `139 s`，`0` 错、`0` 警告、`0` `sorry`、`0` 自定义公理、`0` `native_decide`（表 5）。其中 `CertifiedTraceWitnesses.lean`（58 定理）更以纯内核 `decide` 实时机证了 7 个真实非 EAL 项（含 `SqAlt(1..2)`, `Comm4(1)`, `RC2^8`, `dist_4`）的 31 个非对齐 `Transport` 判等、10,524 步 `BipolarAF` 与 7 份 $Psi$ 证书（体量 `4.44/N`）。

#figure(
  placement: top,
  scope: "parent",
  supplement: "表",
  caption: [统一 28 模块 Lean 4.24.0 机械化验证总库架构（31,602 行 / 1,321 公开定理 / 0 `sorry` / 0 `native_decide`）],
)[
  #set text(size: 7.5pt)
  #table(
    columns: (1.15fr, 1.95fr, 2.35fr),
    inset: (x: 4pt, y: 3.3pt),
    stroke: (x: none, y: 0.4pt + rgb("#CBD5E1")),
    fill: (_, row) => if row == 0 { rgb("#F1F5F9") } else { none },
    [*证明支柱*], [*代表 Lean 4.24.0 模块*], [*核心机证定理*],
    [*物理势能与 10-Tag 语义*], [`BipolarAF10TagCertificate`, `UnifiedSafeRopeSoundness`, `LambdascopeFPlusSoundness`, `PureFPlus10TagAndSafeEta`, `EngineOptsSoundness`], [`(4, 6, 21)` 最小势能与 $14u$ / $8u$ 界；AG98 12 守卫与 `Pure-F+` 全双射；10-Tag 零求值需求控制；`Always-Move-Dup`、`bgSort` 与 1-Bit `solo`],
    [*RAM 势能与组合代数界*], [`RAMPotentialAndEffectiveBranch`, `PatriciaBitAltRank`, `BranchSkeletonF2Bound`, `ThompsonAbelianizationAndGrafting`, `KirchhoffAndDynCloneSoundness`, `BKAlgebraBounds`, `CausalCopyTax`], [四分量 $Psi$ 与因果记账；CFP 阿贝尔化 $Phi : F -> ZZ^2$；Kirchhoff 上同调 `H1b`；`ts(w_beta) >= 2`；2 状态 3 栈符号 DPDA；无界 `cBr` 严格分离],
    [*`Transport` 与 `BufDeque`*], [`TransportCertKernel` (`160`), `BidirectionalApartAndDeque` (`156`), `CertifiedTraceWitnesses` (`58`)], [71 规则 `CertDAG` 可靠性与 `checkCost <= 8 |dag|`；$2^(60)$ 见证与 $O(k)$ 中插平方族；`BufDeque` $O(1)$ 头弹出；纯内核实时机证真实 $cal(C)_("v1")$ 轨迹],
    [*通信与表示无关下界*], [`CommComplexityAndDynObsEquiv`, `Wave3CommBounds`, `BKModelHierarchySpec`, `Addendum2Synthesis`, `SnapshotCutWidthBounds`], [`DISJ_1` 不可能、交换子 `DISJ_k`、规范不变性壁垒；表示无关 `Model W3` 鸽巢下界与保序单线置换障碍],
  )
]

= 相关工作

*最优规约与括号/分隔符体系.* Lamping（1990）首创交互网最优 $lambda$-规约算法，Gonthier、Abadi 与 Lévy（1992）揭示其几何括号语义，Asperti 与 Guerrini（1998）及 BOHM 推广至完整高阶规约并提出安全折叠，van Oostrom 等（2004）的 Lambdascope 以分隔符进一步简化规则。然而，正如 Asperti 与 Mairson（1998）及本文 `dist_k` 与 BLC 审计所证实，显式逐个传播一元括号或分隔符在低柯氏复杂度自组合项上必付指数记账税。本文以懒惰共享绳 DAG、热带包围盒与零切片 `Transport` 彻底绕开显式一元括号墙。

*交互网编码与 $Delta$-Nets.* Mackie（2004）研究了高效交互网 $lambda$-编码；Salvadori（2025）提出多端口层次扇 $Delta K$-Nets。同一 Rust 基准框架下的对比表明，$Delta K$-Nets 在 `tests_eal` 上仍付 `67.8%` 一元步，且在 `dist_5`（$Theta(9^k)$）、`LS_btree(8)` 与 `C2^4` 上超时。

*交互网复杂度与 Gimenez–Moser（POPL 2016）.* 本文与 Gimenez 和 Moser 的奠基性工作 _The Complexity of Interaction_ 高度互补。他们针对*弱规约、带显式盒*的交互网，以带尺寸注解的类型系统与调度相关静态势能刻画串行步数与并行深度。本文则面向*强规约、无盒的完整 UTLC 最优交互网*，直面动态演化的非阿贝尔 Thompson-$F$ 记账瓶颈：四层成本模型、`(4, 6, 21)` 物理势能（定理 1）、四分量 RAM 势能 $Psi$（定理 2）、线性校验 `Transport` 证书（定理 3）以及非阻塞两层同构并发架构（定理 4），在动态运行期维度上直接推进了 Gimenez 与 Moser 在 §9 提出的展望——将复杂度分析拓展至*非弱规约、最优串行规约与并行规约*。

= 结语与开放问题

本文系统刻画了完整无类型 $lambda$-演算在极化交互网 S8S10 上进行严格局部最优记账的复杂度全景：工程与算法上，Mechanism A 已压平至线性/近常数，Mechanism B 在 $2.87 times 10^(47)$ bit 的 `Comm4_Sq(3)` 上以零回退压入 $u^(1.3)$；架构上，两层融合 `IN4IN` 同时实现全 10 族近线性与 `Omega` 严格 $O(1)$ 空间；形式化上，28 模块零 `sorry` Lean 4.24.0 总库贯通了从物理势能到真实轨迹校验的完整链条。

秉持严格证据纪律，全部未解核心收束为三条清晰干净的 #tag("[开放]") 命题：
1. *完整 `allAPP` UTLC 无条件有效分支上界*：不预设紧支撑边仅源自 `dc = 0` 恒等组合子，从 `Kirchhoff`、`ts(w_beta) >= 2` 与 Hyland–Ong 参数性（`F4`）出发，无条件证明一切闭 UTLC 规约皆有 $B_"total" = O(N "polylog" N)$。
2. *普适 `Transport` 证书规模多项式对数界*：将定理 3 的 $O(k)$ 构造推广至一切闭 UTLC 轨迹的 $"CertSize"_cal(P) (D_cal(T), Q_cal(T)) = O(N "polylog" N)$，或借 `PolySatBK` 三支柱饱和系统确立完整 UTLC 确定性多项式记账的存在性定理。
3. *纯 UTLC 单区域表示无关 `Model W3` 封口*：在已机证单线 Thompson-$F$ 保序性禁止非恒等置换的基础上，判定闭 UTLC 能否经由单调子集注入将超多项式区分状态汇聚至 $O(1)$ 条非桥边。

#v(4pt)
#heading(level: 1, numbering: none)[参考文献]
#set text(size: 7.7pt, lang: "en")
#set par(leading: 0.52em, spacing: 0.35em, hanging-indent: 14pt)

[1] A. Asperti and S. Guerrini. _The Optimal Implementation of Functional Programming Languages._ Cambridge Tracts in Theoretical Computer Science, Vol. 45, Cambridge University Press, 1998.

[2] A. Asperti and H. G. Mairson. Parallel Beta Reduction is not Elementary Recursive. In _POPL '98_, pp. 303–315, 1998.

[3] J. W. Cannon, W. J. Floyd, and W. R. Parry. Introductory Notes on Richard Thompson's Groups. _L'Enseignement Mathématique_, 42(2):215–256, 1996.

[4] S. Gimenez and G. Moser. The Complexity of Interaction. In _POPL '16_, pp. 243–255, 2016.

[5] G. Gonthier, M. Abadi, and J.-J. Lévy. The Geometry of Optimal Lambda Reduction. In _POPL '92_, pp. 15–26, 1992.

[6] A. Jeż. Recompression: A Simple and Powerful Technique for Word Equations. _Journal of the ACM_, 63(1):4:1–4:51, 2016.

[7] H. Kaplan and R. E. Tarjan. Purely Functional, Real-Time Deques with Catenation. _Journal of the ACM_, 46(5):577–603, 1999.

[8] Y. Lafont. Interaction Nets. In _POPL '90_, pp. 95–108, 1990.

[9] J. Lamping. An Algorithm for Optimal Lambda Calculus Reduction. In _POPL '90_, pp. 16–30, 1990.

[10] J.-J. Lévy. _Réductions correctes et optimales dans le lambda-calcul._ Thèse d'État, Université Paris VII, 1978.

[11] I. Mackie. Efficient $lambda$-Evaluation with Interaction Nets. In _RTA '04_, LNCS 3091, pp. 155–169, 2004.

[12] L. Salvadori. $Delta$-Nets: Interaction Nets for Optimal Reduction. _arXiv:2505.20314v4_, 2025.

[13] J. Tromp. Binary Lambda Calculus and Combinatory Logic. In _Randomness and Complexity, from Leibniz to Chaitin_, pp. 237–260, World Scientific, 2007.

[14] V. van Oostrom, K.-J. van de Looij, and M. Zwitserlood. Lambdascope: Another Optimal Implementation of the Lambda-Calculus. In _ALPS '04_, 2004.
