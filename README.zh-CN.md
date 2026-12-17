# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.6）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **双论文机证发表蓝图：** [Paper A](./docs/PAPER_A_BLUEPRINT.md) · [Paper B](./docs/PAPER_B_BLUEPRINT.md) · **最新总报（Sprint 31–38）：** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 37](./docs/sprint37_16track_dual_summit_synthesis.md) · **[Sprint 38（8 路纯 Boss 外科手术总报）](./docs/sprint38_8track_boss_kill_synthesis.md)**

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

> **严格认知标签**：`[机证]` = Lean 4.24.0 独立零信任核验通过；`[已证]` = Rust/CUDA 可执行验证全通过；`[实测]` = CPU/GPU 实跑观测；`[证伪]` = 明确推翻过强猜想或天真路线；`[开放]` = 尚未闭合的纯数学前沿义务。

---

## v4.6 核心里程碑速览（Sprint 38：196/196 零 `sorry` 机证库 + 诚实 0/1 Boss 外科手术壁垒 + `ORLC38` 全基准加速新纪录 + 零 KR 确定性 `MatrixSLP`）

1. **统一 196 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`，`[机证]`）**：
   - 共 **`196` 模块 / `727,153` 行 / `18,713` 条公开 + `5,461` 条私有 = `24,174` 条机证定理**，纯 `Init`/`Std` 零 Mathlib（**`167` 独立模块 + `29` 活体上游 `s8s10-bookkeeping` 桥接**），离线一键 `verify_all_196.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.6 新增 8 大独立模块（Sprint 38：`+7,650` 行，`+279` 公开 / `+6` 私有 = `+285` 总定理；诚实 0/1 裁决——Boss 1 与 Boss 2 均未无条件击杀，故 Minor `+0.1`）**：
     - **Boss 1 外科手术排雷与活路锁定（`38A–38D`）**：`38A` 机证 **0 公理逐边不可能定理**（因 `PA1 ∘ PA1` 自身放大 `P=6`，任何逐边不变量均不可能证出 `StCAS_piece ≤ 1`），并用 **2-bit Kirchhoff 势能 `φ ∈ {0, 1, 2}`** 封死全部 6 种放大器（`88/88` 零违例）；`38B` 用 25 节点 7 步纯 `beta` 闭项 **`termMRef`** 内核级 `[证伪]` `37A` 引理并提纯出存活原子引理 **`Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`**（仍推 6 次 `DetPolyRAM`）；`38C` 机证允许 $O(\log u)$ 次自共享放大仍推 **`FullUTLC_DetQuasiPolyRAM`** 并封死窄门 `L1`；`38D` 在 `1,530` 次对偶/CPS/$\eta$ 跑次中证实 `PA1 ∘ PA2` 仍 `0 / 828` 破口。
     - **Boss 2 历史最快纪录、支撑内指数非仿射壁垒与零 KR `MatrixSLP`（`38E–38H`）**：`38E`（`ORLC38`）刷爆全基准纪录（`AltS1` **`3.45–4.25×`**、`DoubleConj` **`5.13–8.26×`**、`AltS1 beta_ops` **`17.5×`**、受控 `sh=0` 回路 **`35.10×`** 精确线性塌缩），同时 `[证伪]` 任何局部分片/柱面树（`38F` `PieceTree38` `OLS=1.910`）击穿 `AltS1`（支撑内查询产生指数爆炸非仿射位长 `45 → 33,314,042`，需全局 DAG 重结合/代数消除）；`38G` 完成 **`11,783` 次零 Karp–Rabin 精确 `MatrixSLP` `equal` 查询**（`0` 错配，`avgSt=1.00–1.02`）；`38H` 无条件机证 `Q_dual = O(n+u)` 并将猜想 A 几何半壁压成单一开放引理 **`UTLC-CG2`**。
   - **完整保留 v4.2–v4.5 全部 `188` 模块（零字节改动）**：含上游 [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27)（`AllLAPPGrandSlam`/`MixedPlacementMaskRead`/`PlacementTrichotomy`）、`StCAS_piece ≤ 1`（`2,635/2,635` 跑次，`37D`）、2-hole `MatrixSLP` 击穿缺口 U4（`37J`）、陪集 Schreier 图 Følner 顺从性（`37M`）、[PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md)（`37O`）、全闭 UTLC 无条件 `allLAPP` `O1–O4` 大满贯（`36K`）、`T5` 证伪与 `maskRead` 修复（`36I`）、无条件 `R_cm=0`（`36B`/`36M`）、$\mathrm{Stab}_F(1)\cong F\times F$（`36O`）、零 Mathlib 纯 `Nat` Razborov (1992) 双边误差 `R_{1/3}(DISJ_k)=Ω(k)` 与五支柱 `GrandUnifiedBKMathTheory.lean`（`35X`）。
2. **旗舰零 `unsafe` 平铺 Slab 引擎 `engines/in4in_gpu_slab_rs`（`v0.7.0`，`#![forbid(unsafe_code)]`，`0` 外部依赖，`0` 警告，`36/36` 测试 PASS `[已证]`/`[实测]`）**：
   - 全部 10 个 GPU/ASIC POD 结构体字节宽位级不变（`L0Slot=32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot=64B`、`IOMsg=32B`），32 项预分配容量零堆增长、零泄漏（`60/60` 基准）。
   - 零字节增量融汇 Sprint 36 两大数学突破：**`36G` `BetaQuery` 半空间对偶**（`(U·V)(o) ≤ o ↔ U(o) ≤ V⁻¹(o)` + 无锁平铺 `CtlBetaThreshTable`/`CtlRevBasePtTable` + 巨型 DAG 门控）与 **`36E` 前缀守卫局部 `id` 转发别名**（`CtlLocalIdForwardTable` + `O(1)` 子槽 `lead0` 剥离 + `head64` 快路径）。
   - **实测战果（`v0.7.0` vs `v0.6.0` / `v0.5.0`）**：**`tests`（`1,197/1,197`，`0` 超时，`13.24 s`，`372.55M` L1 步，较 `v0.6.0` `-4.56%` / 较 `v0.5.0` 暴降 `-42.8%`）**、`tests_eal`（`532/532`，零 L1 分配，`1.65 ms` 4T）、`uni.blc` Tower-2（`50/50`，`12.75 s`）、`AltB68B0101_S1(4..16)` OLS `1.6877 → 1.6502`（`0` 误触发）、`FC20_4step`（L1 `-1.38%`）、`DoubleConj_m(6..8)`（L1 `-0.68% ~ -1.08%`）、`Omega(200k)` 严 $O(1)$（`191.9 ms`，零泄漏）。详见 [docs/in4in_gpu_slab_v07_report.md](./docs/in4in_gpu_slab_v07_report.md)。
3. **实机 RTX 4080 全设备零主机往返 CUDA `IN4IN-HW v0.3`（`engines/in4in_cuda_v03`，`nvcc 12.8 -arch=sm_89`，`/W4` `0` 警告，`11/11` POD `static_assert` `[实测-GPU]`）**：
   - 批量 `Omega(65,536×1,000)` 达 **`1.758 GIPS` / `788.1 GB/s`**（较 `v0.2` `+10.1%`，`100%` 合并访存），`C2 C2 → C4` **`0.95 ms`（`84.2×` 提速，`IO=0`）**，**`DoubleConj_m(4..8)` 100% 全设备零主机往返跑通（`m=8` 仅 `461.2 ms`，精确 `C8` 范式）**，`34/34` 非 EAL + `532/532` `tests_eal` 位级一致 + 全 Slab `0` 泄漏。详见 [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md)。
4. **可移植 Vulkan 1.3 / SPIR-V 与 IEEE 1800-2017 SystemVerilog RTL（`engines/in4in_vulkan_spirv_rtl`）**：
   - `6/6` 着色器通过 `spirv-val --target-env vulkan1.3`，RTX 4080 Vulkan 实机 **`1.8004 GIPS`**；5 模块 `1,672` 行可综合 RTL + 零 `unsafe` 周期级仿真器（`35,277` 条 SVA 全过）。

---

## 推荐阅读路径

- **Sprint 31–38 八轮总报**：**[Sprint 38（8 路纯 Boss 外科手术总报）](./docs/sprint38_8track_boss_kill_synthesis.md)** · [Sprint 37（16 路双峰顶总攻总报）](./docs/sprint37_16track_dual_summit_synthesis.md) · [Sprint 36（24 路终局总报）](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 35 (24 路大一统)](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 34 (12 路)](./docs/sprint34_12track_master_synthesis.md) · [Sprint 33 (10 路)](./docs/sprint33_10track_master_synthesis.md) · [Sprint 32 (10 路)](./docs/sprint32_10track_master_synthesis.md) · [Sprint 31 (10 路)](./docs/sprint31_10track_master_synthesis.md)
- **旗舰引擎与实机 GPU / RTL 报告**：[**`in4in_gpu_slab_rs v0.7.0`**](./docs/in4in_gpu_slab_v07_report.md) · [`in4in_gpu_slab_rs v0.6.0`](./docs/in4in_gpu_slab_v06_report.md) · [`in4in_gpu_slab_rs v0.5.0`](./docs/in4in_gpu_slab_v05_report.md) · [RTX 4080 CUDA `v0.3`](./docs/cuda_full_device_v03_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **论文与发表蓝图**：[Paper A 机证发表蓝图](./docs/PAPER_A_BLUEPRINT.md) · [Paper B 机证发表蓝图](./docs/PAPER_B_BLUEPRINT.md) · [9 页 POPL 风格论文初稿 PDF](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
