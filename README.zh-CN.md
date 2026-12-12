# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v3.0）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **6 页精排版架构解析 PDF：** [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf) · **最新总报：** [Wave 4 理论](./docs/theory_wave4_synthesis_zh.md) · [Rust v3.6](./docs/rust_ls10_v36_report.md) · [多核 IN4IN](./docs/rust_in4in_multicore_report.md)

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

---

## v3.0 核心突破速览

1. **原生零依赖 Rust `Pure-F+` 引擎 `ls10_bk_rs_v36`（`engines/pure_fplus_ls10_rs`，`v0.3.6`，`0` 外部 crate、`0` 警告、`21/21` 测试、`0` 泄漏）**：
   - **16B 混合任意精度 `BitLen` + `BitNode` 缩身 30%（`112B`）+ `O(1)` `ZerosNode` + 对称双端进位队列 + 通用 Thompson T1/T2 移位 + 零切片确定性 `Transport(L,X,Y,R)`（`trans_fb == 0`，恶意伪造 128-bit KR 碰撞 `0/250` 误报）**：
     - **`SqAltF0F1(6)`**（**$1.035\times 10^{41}$ bit**）：**`1.651 s` 原生停机**（`None` `1.543 s`），`T_BK/(u log₂² u) = 0.832`，标度指数 $\alpha = \mathbf{1.1960}$；
     - **`Comm4_Sq(3)`**（**$2.87\times 10^{47}$ bit**）：**`2.528 s` 原生停机**（同场较 `v3.5` 提速 **`2.02×`**，`BitNode` 分配量暴降 **`6.12×`**），`T_BK/(u log₂² u) = 0.696`；
     - **`Comm4_Sq(4)`**（**$5.45\times 10^{182}$ bit，183 位十进制数——超越 `U256` $10^{105}$ 倍**）：`9.40 s` 突破百万步提交，`120.1 s` 跑至 `1,304,732` 步，**`T_BK/(u log₂² u)` 跨 4 级严格单调递减（`0.895 → 0.776 → 0.696 → 0.639`）**，$\alpha = \mathbf{1.1621}$，零溢出、零泄漏。
   - **真实世界零回归**：`tests` 4T **`1,197/1,197`（100% $\alpha$-eq）**、`tests_eal` `532/532`（同场快 `4.6%`，100% L0）、`#885` 吞吐 `+24.2%`、`uni.blc` 2 层塔 **`50/50`**、`Omega_100k` 恒定 `8` 活格（$O(1)$）。
2. **原生零 `unsafe` 多核两层“IN for IN”引擎 `in4in_fused_rs`（`engines/in4in_fused_rs`，`v0.1.0`，`0` 外部 crate、`0 unsafe`、`0` 警告、`6/6` 测试）**：
   - 将 BK 本身实现为**严格一阶、强正规化、调度无关的 Layer-1 交互网**（IO 组合子多对一 `MemoCell` + 迭代原子 `ERA` RC 回收 + Thompson 移位折叠 + `TransportLCP`，零三层 Meta-Meta-BK！）。
   - **`148 / 148`** 13 种调度（10 种单线程 + `1T/2T/4T`）100% 比特精确合流且 **`100%` 零泄漏**；**`Omega(100k)`** 恒定 `12` 个 L0 节点与 `17..20` 个活 `MemoCell`（严格 $O(1)$ 空间）。
   - **真实多核加速**：`SqAltF0F1(5)` 单项 4T 加速 **`2.30×`**（空载 `145.15 ms`），`RC2^40` 仅 `3.29 ms`（反超单体 `v3.5`），`tests_eal` 4T **`3.62×`**、`tests` 4T **`3.55×`**。
3. **AG98 主线引擎 `engines/ag98_proto61_rs`（`v0.3.1`）**：
   - `tests` `1,196/1,197`（1T `11.03 s`）、`tests_eal` `532/532` 仅 `5.77 ms`（100% L0）、`uni.blc` 1 层塔 **`1,174–1,177/1,197`（反超 Tromp `nf.c`）**、`Omega_100k` 恒定 **`4` 活格**。
4. **统一 35 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`）**：
   - 共 **35 模块 / 42,160 行 / 1,748 条公开定理（1,886 总计）**，纯 `Init`/`Std` 零 Mathlib（`34` 独立模块 + `1` 上游桥接模块 `RAMCostCertificate.lean`），离线一键 `170.6 s` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0` `native_decide`。
   - v3.0 新增 7 大核心模块（`10,558` 行、`427` 条公开定理）：
     - `PolySatSoundnessAndAllLAPP`（133 条）：三支柱饱和可靠性与条件 `PolyRAM`、`allLAPP` 无极性翻转免 `Apart`-on-`ANN` 与单次 `dupPos >< app` 极性翻转击穿定理；
     - `Wave4AllLappPolyRAM`（31 条）：纯惰性子机 `allLAPP` 无条件 `PolyRAM(n + u_allLAPP)` 框架；
     - `Wave4PolySatComplexity`（22 条，零 `Classical.choice`）：有限事件见证推出确定性 `PolyRAM`；
     - `Wave4MonoInjBounds`（44 条）：单线保序子集单射 `MonoInj_k` 击穿表示无关 `Model W3` 与 `upRay1` 盲区定理；
     - `SLPEqAndTransportBounds`（89 条）：`S0` 归约静态 `SLP-EQ`、有界偏移强线性算法与 `PhaseShiftedCrossCut` $\Theta(g^2)$ 障碍；
     - `S0WordWidthAndLengthBarrier`（44 条）：无 `split` 证伪 Gawrychowski $\Omega(\log N)$、`Add-SLP` 字宽壁垒与光滑数击穿单字模哈希；
     - `SLPEqPITAndRecompressionBounds`（64 条）：Thue (1912) 无重叠/无立方串形式化、局部重压缩 $\Omega(\log N)$ 轮次无条件下界 vs `Transport` $O(g)$ 严格分离。
5. **9 页 Gimenez–Moser POPL'16 风格论文初稿（[docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)）**：
   - 双栏 ACM/POPL 学术排版，内嵌 5 幅矢量配图（含 Markdown 与 Typst 0.14.2 源码），系统串联从 Lamping 最优规约到 S8S10 势能、Transport 证书、IN4IN 硬件原语分离及压缩字符串复杂度的完整图景。

---

## 核心图解

![S8S10 10 标签交互规则与极性相变边界](./docs/figures/fig1_s8s10_rules.png)

![两层同构交互网 S8S10-IN4IN 架构](./docs/figures/fig4_in4in_architecture.png)

![Mechanism B 至 5.45e182 bit 实测标度曲线](./docs/figures/fig5_mechanism_b_scaling.png)

---

## 推荐阅读路径

- **9 页 POPL 风格论文初稿（首选总览）**：[docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · [Markdown 源码](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.md)
- **最新工程报告**：[Rust v3.6 至 $5.45\times 10^{182}$ bit](./docs/rust_ls10_v36_report.md) · [多核零 `unsafe` IN4IN](./docs/rust_in4in_multicore_report.md)
- **最新理论与历史难题攻关报告**：[Wave 4 理论总报](./docs/theory_wave4_synthesis_zh.md) · [`B_total` 与单切面 `W3`](./docs/unconditional_btotal_and_w3_report.md) · [`SLP-EQ` 强多项式攻关](./docs/sprint24_slp_eq_report.md) · [`S0` 字宽与长度壁垒](./docs/sprint24_s0_wordwidth_report.md) · [`PIT` 去随机与 Thue–Morse 重压缩下界](./docs/sprint24_pit_recomp_report.md)
- **PL 学者架构图解 PDF**：[docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
