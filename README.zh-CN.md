# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.5）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **双论文机证发表蓝图：** [Paper A](./docs/PAPER_A_BLUEPRINT.md) · [Paper B](./docs/PAPER_B_BLUEPRINT.md) · **最新总报（Sprint 31–37）：** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · **[Sprint 37（16 路双峰顶总攻总报）](./docs/sprint37_16track_dual_summit_synthesis.md)**

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

> **严格认知标签**：`[机证]` = Lean 4.24.0 独立零信任核验通过；`[已证]` = Rust/CUDA 可执行验证全通过；`[实测]` = CPU/GPU 实跑观测；`[证伪]` = 明确推翻过强猜想或天真路线；`[开放]` = 尚未闭合的纯数学前沿义务。

---

## v4.5 核心里程碑速览（Sprint 37：上游 PR #27 + 188/188 零 `sorry` 机证库 + 双峰顶精准提纯 & Paper B 蓝图 + `in4in_gpu_slab_rs v0.7.0`）

1. **上游 `s8s10-bookkeeping` 洁净修订与 PR #27 正式落盘（`37U`，`[机证]`）**：
   - 提交 [Flatency/interaction_nets_s8s10_bookkeeping_proposition#27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27)，新增 3 个上游模块（`47,246` 行 / `1,163` 定理：`AllLAPPGrandSlam.lean`、`MixedPlacementMaskRead.lean`、`PlacementTrichotomy.lean`），100% 通过上游全套 CI 门禁（`lake --wfail build S8S10`、`verify.py audit`、`verify.py full`）。
2. **统一 188 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`，`[机证]`）**：
   - 共 **`188` 模块 / `719,503` 行 / `18,434` 条公开 + `5,455` 条私有 = `23,889` 条机证定理**，纯 `Init`/`Std` 零 Mathlib（**`159` 独立模块 + `29` 活体上游 `s8s10-bookkeeping` 桥接**），离线一键 `verify_all_188.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.5 新增 14 大独立模块（Sprint 37：`+28,772` 行，`+1,205` 公开 / `+1,237` 总定理）核心突破**：
     - **峰顶宝石 1 排雷与定向锁定（`37A–37F`）**：`37A` 用 2 步线性闭项 `termMLin` 构造性证伪朴素边级 `Open_S8S10_PathLegality` 并提纯出非恒等守卫原子引理 **`Open_LiftedS8S10_NonIdCrossBoxImpossibility`**（仍推出全 UTLC 6 次 `DetPolyRAM`）；`37C` 机证 `r_min(Ω_u)=u-2=Θ(u)` 彻底排除非递归 Böhm 多类型捷径；`37D` 在 **6 调度 × 7 类极端对抗 `2,635/2,635` 跑次中证实 `StCAS_piece ≤ 1` 零破口**（全部 `602/602` 平衡汇合 100% 落入精确逆元抵消 `64.45%` + 共线 `PA2 ∘ PA1` `35.55%`）；`37B` 机证全 25 规则盒深窗/Kirchhoff/奇 $\beta$ 漂移；`37E` 机证 $O(1)$ 二进支撑区间代数 `SuppBox`；`37F` 机证窄门 `L1` ↔ `DetQuasiPolyRAM` 精确对偶。
     - **峰顶宝石 2、缺口 U4 击穿与 Pure-$F^+$ 桥（`37G, 37I–37L`）**：`37J` 证伪 1-hole `Context-SLP` 并无条件机证 **2-hole/$k$-hole `MatrixSLP` 彻底击穿缺口 U4**（真实闭 UTLC 压平至 `1.49–3.11 log₂|D|`）及 Fermat-LCM 下随机 Karp–Rabin 100% 碰撞失效；`37K` 证实 `Q_active_core=O(u)` 扛住 12 类对抗 UTLC 族（`37/37` 跑次，`max Q/|V|=1.650`）；`37I` 机证 4 分量 Word-RAM 势能 $T_{\mathrm{RAM}} = O((n+u+Q_{\mathrm{active\_core}}+Q_{\mathrm{dual}})\log N)$；`37G` 将 2D 惰性包装 SLP 压至线性 `OLS=0.832`（`12.18×`）并精准锁定 `AltS1` 最后 3 处残余；`37L` 机证 `Pure-F+` 26 规则模拟桥并在 6 个关键反例上实现内核级 `0` 错配。
     - **深层群几何、动态信息论与双论文体系（`37M–37O`）**：`37M`（`4,602` 行 / `194` 定理）无条件机证陪集 Schreier 图 $\Gamma(F,\mathrm{Stab}_F(1)) \simeq \mathrm{Dyad}_{>0}$ **是 Følner 顺从的**（将 $F$ 任何潜在非顺从性隔离在 $\mathrm{Stab}_F(1)$ 纤维内）；`37N` 机证 `36O=36E` 动态商统一与 BLC 轨迹柯氏熵 $K(\mathrm{trace}) \le |t|_{\mathrm{BLC}} + O(\log u)$；`37O` 完成 Paper A / Paper B 解耦终局主证书与 [PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md)。
   - **完整保留 v4.2–v4.4 全部 `174` 模块（零字节改动）**：含全闭 UTLC 无条件 `allLAPP` `O1–O4` 大满贯（`36K`）、`T5` 证伪与 `maskRead` 修复（`36I`）、Placement 三元配属（`36L`）、全 Thompson 群 $F$ 无条件 `R_cm=0`（`36B`/`36M`）、$\mathrm{Stab}_F(1)\cong F\times F$（`36O`）、零 Mathlib 纯 `Nat` Razborov (1992) 双边误差 `R_{1/3}(DISJ_k)=Ω(k)` 与五支柱 `GrandUnifiedBKMathTheory.lean`（`35X`）。
3. **旗舰零 `unsafe` 平铺 Slab 引擎 `engines/in4in_gpu_slab_rs`（`v0.7.0`，`#![forbid(unsafe_code)]`，`0` 外部依赖，`0` 警告，`36/36` 测试 PASS `[已证]`/`[实测]`）**：
   - 全部 10 个 GPU/ASIC POD 结构体字节宽位级不变（`L0Slot=32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot=64B`、`IOMsg=32B`），32 项预分配容量零堆增长、零泄漏（`60/60` 基准）。
   - 零字节增量融汇 Sprint 36 两大数学突破：**`36G` `BetaQuery` 半空间对偶**（`(U·V)(o) ≤ o ↔ U(o) ≤ V⁻¹(o)` + 无锁平铺 `CtlBetaThreshTable`/`CtlRevBasePtTable` + 巨型 DAG 门控）与 **`36E` 前缀守卫局部 `id` 转发别名**（`CtlLocalIdForwardTable` + `O(1)` 子槽 `lead0` 剥离 + `head64` 快路径）。
   - **实测战果（`v0.7.0` vs `v0.6.0` / `v0.5.0`）**：**`tests`（`1,197/1,197`，`0` 超时，`13.24 s`，`372.55M` L1 步，较 `v0.6.0` `-4.56%` / 较 `v0.5.0` 暴降 `-42.8%`）**、`tests_eal`（`532/532`，零 L1 分配，`1.65 ms` 4T）、`uni.blc` Tower-2（`50/50`，`12.75 s`）、`AltB68B0101_S1(4..16)` OLS `1.6877 → 1.6502`（`0` 误触发）、`FC20_4step`（L1 `-1.38%`）、`DoubleConj_m(6..8)`（L1 `-0.68% ~ -1.08%`）、`Omega(200k)` 严 $O(1)$（`191.9 ms`，零泄漏）。详见 [docs/in4in_gpu_slab_v07_report.md](./docs/in4in_gpu_slab_v07_report.md)。
4. **实机 RTX 4080 全设备零主机往返 CUDA `IN4IN-HW v0.3`（`engines/in4in_cuda_v03`，`nvcc 12.8 -arch=sm_89`，`/W4` `0` 警告，`11/11` POD `static_assert` `[实测-GPU]`）**：
   - 批量 `Omega(65,536×1,000)` 达 **`1.758 GIPS` / `788.1 GB/s`**（较 `v0.2` `+10.1%`，`100%` 合并访存），`C2 C2 → C4` **`0.95 ms`（`84.2×` 提速，`IO=0`）**，**`DoubleConj_m(4..8)` 100% 全设备零主机往返跑通（`m=8` 仅 `461.2 ms`，精确 `C8` 范式）**，`34/34` 非 EAL + `532/532` `tests_eal` 位级一致 + 全 Slab `0` 泄漏。详见 [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md)。
5. **可移植 Vulkan 1.3 / SPIR-V 与 IEEE 1800-2017 SystemVerilog RTL（`engines/in4in_vulkan_spirv_rtl`）**：
   - `6/6` 着色器通过 `spirv-val --target-env vulkan1.3`，RTX 4080 Vulkan 实机 **`1.8004 GIPS`**；5 模块 `1,672` 行可综合 RTL + 零 `unsafe` 周期级仿真器（`35,277` 条 SVA 全过）。

---

## 推荐阅读路径

- **Sprint 31–37 七轮总报**：**[Sprint 37（16 路双峰顶总攻总报）](./docs/sprint37_16track_dual_summit_synthesis.md)** · [Sprint 36（24 路终局总报）](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 35 (24 路大一统)](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 34 (12 路)](./docs/sprint34_12track_master_synthesis.md) · [Sprint 33 (10 路)](./docs/sprint33_10track_master_synthesis.md) · [Sprint 32 (10 路)](./docs/sprint32_10track_master_synthesis.md) · [Sprint 31 (10 路)](./docs/sprint31_10track_master_synthesis.md)
- **旗舰引擎与实机 GPU / RTL 报告**：[**`in4in_gpu_slab_rs v0.7.0`**](./docs/in4in_gpu_slab_v07_report.md) · [`in4in_gpu_slab_rs v0.6.0`](./docs/in4in_gpu_slab_v06_report.md) · [`in4in_gpu_slab_rs v0.5.0`](./docs/in4in_gpu_slab_v05_report.md) · [RTX 4080 CUDA `v0.3`](./docs/cuda_full_device_v03_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **论文与发表蓝图**：[Paper A 机证发表蓝图](./docs/PAPER_A_BLUEPRINT.md) · [Paper B 机证发表蓝图](./docs/PAPER_B_BLUEPRINT.md) · [9 页 POPL 风格论文初稿 PDF](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
