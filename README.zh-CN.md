# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系

> **English README:** [README.md](./README.md) · **6 页精排版架构解析 PDF（方便传播阅读）:** [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf)

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的阶段性学术与工程成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

---

## 核心成果速览

1. **双原生零依赖 Rust 引擎（`0` 外部 crate、`0` 编译警告、`0` 语义错配、`live_ropes == 0 && live_bits == 0`）**：
   - **AG98 主线 `engines/ag98_proto61_rs`（`v0.3.1`）**：
     - `strong-reduction-tests` **`1,196 / 1,197`**（`0` 错，1T `11.03 s`，追平 Optiscope）；
     - `tests_eal` **`532 / 532` 仅 `5.77 ms`（100.0% Layer-0 零 BK 直通）**；
     - `uni.blc` 1 层自解释器塔 **`1,174–1,177 / 1,197`**（1T 官方协议**反超 Tromp `nf.c` 的 `1,170`**，`0` 错）；
     - 3.30 万亿比特炸弹 `RC2^40_NOT_C2g` 仅 **`0.316 ms`（0 堆比特）**，`Omega 100k` 仅 **`4` 个活节点（`0` 绳、`0` 比特、`13.95 ms`）**。
   - **Pure-$F^+$ 极简线 `engines/pure_fplus_ls10_rs`（`v0.2.1`）**：
     - 关键守卫减半（`6` vs `12`），`LS10Cell = 96 B`（精确 1.5 条 L1 缓存行）、`LSSafeRope = 72 B`、`BitSlp = 8 B`；
     - `tests` 全 4 配置（含 100% 严格 Lévy 最优 `--strict-opt` 4T）均 **`1,196 / 1,197`**，`tests_eal` **`5.88 ms`**；
     - **`uni.blc` 2 层自解释器塔全 4 配置满分 `50 / 50 (100%!)`**（4T 仅 `6.59 s`，1T `--strict-opt` `16.46 s` 零超时！）；
     - 1 层塔 **`1,114 / 1,197`**，`G_15_100k` 仅 **`132.4 ms`**，`C2^5` 仅 **`164.4 ms`**，`Omega 100k` 仅 **`8` 个活节点（`0` 比特）**。
2. **统一 21 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`）**：
   - 共 **21 个模块 / 19,891 行 / 826 条公开定理（914 总计）**，零 Mathlib 依赖（`20` 独立模块 + `1` 上游桥接模块 `RAMCostCertificate.lean`），离线一键 `50.9 s` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理。
   - 覆盖 `(4, 6, 21)` 物理势能（$T_{\mathrm{silent}} \le 14u$）、二进区间与 Pure-$F^+$ 精确语义、热带包围盒 `(lo, ts, sh)`、10 标签透明需求控制、`K=8` 无锁缓存幂等性、Hyland–Ong 参数性（Theorem F4）、`Always-Move-Dup`、`solo`/`DynClone` 守卫、$\Delta$-Nets 未配对合并充要定理（$0 \le l_B - l_A \le d$）、Kirchhoff 盒深上同调（H1b）与 CFP 交换子核归约（H2d）、`F-SLP` DPDA 等价、`Model W3` 不可能定理（$\Omega(u/\log u)$ 字/节点）、`ts(w_beta) ≥ 2` BFLW 分水岭、Sauer–Shelah 二项叶界、P3b 闭环稳定子群与无挠 `Pow` 轨道塌缩。
3. **破局原型与 $\Delta K$-Nets 忠实对照基线**：
   - `engines/deltanets_baseline_rs/`：按 Salvadori `arXiv:2505.20314v4` 忠实复现的零依赖 Rust $\Delta K$-Nets 引擎（`tests` `1,196/1,197`，4,507 万步同层不等碰撞为 `0`，但 `68.8%` P1 / `95.4%` P2 为一元复制子，且在 `dist_5` / `LS_btree(8)` / `C2^4` 遭遇 $\Theta(9^k)$ 指数超时）。
   - `prototypes/p3b_orbit_jump/`：Pure-$F$ 无 `Bit-SLP` 轨迹 + `Pow` 保序轨道跳跃原型（将 `MultiQuery` 从 $u^{1.59}$ 压回纯线性 $u^{1.006}$、`RC2^40` 提速 `8.2×`）。
   - `prototypes/symbolic_interval_tarjan/`：符号仿射区间宏 + 在线 `contractPol`（Pure-Heavy `LS10 evo_1034` 降 RAM `-37.7%`）+ 单所有权 Tarjan 路径压缩（顺序链压至均摊 $O(1)$/查询，快于 `SO-AVL` `2.34×–4.44×`）。

---

## 核心架构图解

![扇碰撞裁决与惰性共享绳](./docs/figures/fig1_dyadic_bk_geometry.png)

![双精确代数模型、热带包围盒与五级压缩管线](./docs/figures/fig4_math_and_compression_principles.png)

![Rust 原生引擎字节级 L1 缓存行内存布局](./docs/figures/fig6_rust_v3_memory_layout_bytes.png)

---

## 推荐阅读路径

- **PL 学者快速上手（配图 PDF）**：直接阅读 [docs/S8S10_BK_Deep_Architecture_Guide.pdf](./docs/S8S10_BK_Deep_Architecture_Guide.pdf) 或在线阅读 [docs/architecture_guide_zh.md](./docs/architecture_guide_zh.md)。
- **系统专著**：[docs/pl_monograph_zh.md](./docs/pl_monograph_zh.md)。
- **最新 Sprint 19 六路综合裁决**：[docs/sprint19_synthesis_zh.md](./docs/sprint19_synthesis_zh.md)。
- **数学理论上下界总报（EAL vs UTLC、P3b、DS/Tarjan、非顺从性）**：[docs/theory_wave2_breakthrough_zh.md](./docs/theory_wave2_breakthrough_zh.md) 与 [docs/theory_bounds_4tracks_zh.md](./docs/theory_bounds_4tracks_zh.md)。
- **Rust 双引擎完整跑分报告**：[docs/rust_engines_v31_v21_report.md](./docs/rust_engines_v31_v21_report.md)。

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
