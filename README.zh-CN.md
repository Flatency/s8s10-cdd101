# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v2.0）

> **English README:** [README.md](./README.md) · **6 页精排版架构解析 PDF：** [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf) · **最新总报：** [Sprint 20–21](./docs/sprint20_21_synthesis_zh.md) · [Sprint 21B–22](./docs/sprint21b_22_synthesis_zh.md)

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

---

## v2.0 核心突破速览

1. **原生零依赖 Rust `Pure-F+` 引擎 `ls10_bk_rs_v35`（`engines/pure_fplus_ls10_rs`，`v0.3.5`，`0` 外部 crate、`0` 警告、`17/17` 测试、`0` 泄漏）**：
   - **双端缓冲持久化双端队列 + 精确 `U256/I256` + 零切片确定性 `Transport(L,X,Y,R)` 彻底打穿 Mechanism B（`trans_fb == 0`，恶意伪造 128-bit KR 碰撞 `0/200` 误报）**：
     - **`SqAltF0F1(4)`**（$3.10\times 10^{11}$ bit）：**`23.01 ms`**（较 `v3` 提速 **`822.7×`**），`T_BK/(u log₂² u) = 0.895`；
     - **`SqAltF0F1(5)`**（**$2.76\times 10^{21}$ bit**）：**`125.07 ms` 原生停机**，`T_BK/(u log₂² u)` 跨 5 级严格单调递减（`1.171 → 0.869`），标度指数 $\alpha = \mathbf{1.2139}$；
     - **`Comm4_Sq(2)`**（$1.31\times 10^{13}$ bit）：**`34.36 ms`**（提速 **`529.9×`**），`T_BK/(u log₂² u) = 0.806`；
     - **`Comm4_Sq(3)`**（**$2.87\times 10^{47}$ bit**，超出 `u128::MAX`）：**`3.83 s` 原生停机**，`T_BK/(u log₂² u) = 1.129`，标度指数 $\alpha = \mathbf{1.2751}$。
   - **真实世界全面提速**：`tests` 4T **`1,197/1,197`（100% $\alpha$-eq!）**、1T **`13.60 s`**（`-12.8%`）、`tests_eal` `532/532`（`6.36 ms`）、`uni.blc` 2 层自解释器塔 **`50/50`（`7.18 s`）**、`MultiQuery(24)` `2.55 ms`、`dist_12` `1.54 ms`、`RC2^40` `3.82 ms`、`evo_1034_200k` `516.4 ms`、`Omega_100k` `13.35 ms`（恒定 `8` 活节点 $O(1)$）。
2. **AG98 主线引擎 `engines/ag98_proto61_rs`（`v0.3.1`）**：
   - `tests` `1,196/1,197`（1T `11.03 s`）、`tests_eal` `532/532` 仅 `5.77 ms`（100% Layer-0）、`uni.blc` 1 层塔 **`1,174–1,177/1,197`（反超 Tromp `nf.c`）**、`Omega_100k` 恒定 **`4` 活节点**。
3. **两层“IN for IN”同构交互网 BK 架构（`prototypes/in4in_unified_fused/` & `prototypes/in4in_pure_lafont/`）**：
   - 将 BK 本身编译为**严格一阶、强正规化、调度无关的 Layer-1 交互网**（零三层 Meta-Meta-BK！），外层 `WaitPair` 非阻塞并发最高达 `13,120` 步在途规约 / `132` 个并行红对。
   - 确立精确硬件原语边界 **`Model W3 ⊊ 纯无 Memo Lafont + NUM ⊊ Actor-Memo IN4IN (Model W2)`**：融合版原机结合 **IO 组合子多对一 `MemoCell`（`ERA` RC 零泄漏回收）+ Thompson 规范移位阶梯折叠 + 线性移动语义 + `TransportLCP`**，同时达成 **`Omega(50k)` 严格 `20` 活格（$O(1)$ 空间，坍缩 `2,084×`）** 与 **全 10 族近线性交互步**（`106/106` 锁步、`95/95` 读回、`60/60` 十调度合流、`108/108` 零泄漏）。
4. **统一 28 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`）**：
   - 共 **28 模块 / 31,602 行 / 1,321 条公开定理（1,429 总计）**，零 Mathlib（`27` 独立模块 + `1` 上游桥接模块 `RAMCostCertificate.lean`），离线一键 `139 s` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0` `native_decide`。
   - v2.0 新增 7 大核心模块：`RAMPotentialAndEffectiveBranch`（四分量 $\Psi$ 与无界 `cBr` 严格分离）、`CommComplexityAndDynObsEquiv`（`DISJ_1` 不可能、代数 `INDEX_k`、交换子 `DISJ_k`、规范不变性壁垒、四级 $\sim_{G,e}$）、`Wave3CommBounds`、**`TransportCertKernel`**（160 条公开定理、71 条可执行 `CertDAG` 规则、`checkCost ≤ 8·dag.length`、`Omega` 阶梯折叠、0-公理 $2^{60}$ 见证与 $O(k)$ 中插平方族定理）、**`CertifiedTraceWitnesses`**（纯内核实时机证真实 `SqAlt`/`Comm4`/`RC2^8`/`dist_4` 执行轨迹）、**`BidirectionalApartAndDeque`**（156 条定理：双向 `Apart` + `rev` 反例 + `BufDeque` $O(1)$ 头弹出与 `Transport` 等价）、**`SnapshotCutWidthBounds`**（表示无关 `Model W3` 鸽巢下界与保序单线置换障碍）。
5. **慢速多项式饱和、2,029 项 BLC 信息论与 $\Lambda_{\le 2}$ 相变审计**：
   - **`prototypes/polysat_bk/`**：100% 确定性、零随机、零展开、零 Jeż 三支柱饱和引擎，在 75 个 UTLC 基准上达成 **`30,564 / 30,564`（100.00%）零缺口覆盖** 且闭包亚平方 $|Cl|\sim N^{1.00..1.81}$，阴性对照 `BFLW_QBF` 指数暴涨。
   - **[docs/blc_info_vs_bk_report.md](./docs/blc_info_vs_bk_report.md)**：2,029 个闭 BLC 程序实证“辛普森悖论反转”（控 $\log u$ 后 $L_{\mathrm{BLC}}$ 负相关 $-0.354$、放大率 $\gamma$ 正相关 $+0.559$）、高熵随机闭项（含无 $K$-擦除对照）`76%–83%` 零 BK，以及证伪 STLC 内部类型阶单调性。
   - **[docs/lambda2_litmus_and_lineage_report.md](./docs/lambda2_litmus_and_lineage_report.md)**：精确划清 $\Lambda_{\le 2}$ 上 `allLAPP`（`0 / 30,000+` 误差、`dup_app=0`、`rev_cancel=0`）与 `allAPP`（`RC2^3` 与 `L_C2^4` `Apart`-on-`ANN` 反例）的两极相变。

---

## 核心架构图解

![扇碰撞裁决与惰性共享绳](./docs/figures/fig1_dyadic_bk_geometry.png)

![双精确代数模型、热带包围盒与五级压缩管线](./docs/figures/fig4_math_and_compression_principles.png)

![Rust 原生引擎字节级 L1 缓存行内存布局](./docs/figures/fig6_rust_v3_memory_layout_bytes.png)

---

## 推荐阅读路径

- **最新综合报告**：[Sprint 21B–22 九线总报](./docs/sprint21b_22_synthesis_zh.md) · [Sprint 20–21 十线总报](./docs/sprint20_21_synthesis_zh.md)
- **Rust `v3.5` Mechanism B 破壁报告**：[docs/rust_ls10_v35_report.md](./docs/rust_ls10_v35_report.md)
- **PL 学者快速上手（配图 PDF）**：[docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf) · [docs/architecture_guide_zh.md](./docs/architecture_guide_zh.md)
- **前沿理论报告**：[Wave 3 理论总报](./docs/theory_wave3_synthesis_zh.md) · [BLC 信息量 vs BK](./docs/blc_info_vs_bk_report.md) · [$\Lambda_{\le 2}$ 试金石与 Wave 4 谱系](./docs/lambda2_litmus_and_lineage_report.md) · [`S1→S3` 与 `STLC_k+fix` 相变](./docs/s1_to_s3_and_bflw_barrier_report.md)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
