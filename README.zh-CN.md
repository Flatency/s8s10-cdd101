# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.10）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **双论文机证发表蓝图：** [Paper A](./docs/PAPER_A_BLUEPRINT.md) · [Paper B](./docs/PAPER_B_BLUEPRINT.md) · **最新总报（Sprint 31–42）：** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 36](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 37](./docs/sprint37_16track_dual_summit_synthesis.md) · [Sprint 38](./docs/sprint38_8track_boss_kill_synthesis.md) · [Sprint 39](./docs/sprint39_6track_paradigm_shift_synthesis.md) · [Sprint 40](./docs/sprint40_6track_boss1_and_lowerbound_fortress_synthesis.md) · [Sprint 41](./docs/sprint41_6track_boss1_siege_synthesis.md) · **[Sprint 42（6 路 Boss 1 语义新范式总攻总报）](./docs/sprint42_6track_semantic_boss1_synthesis.md)**

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

> **严格认知标签**：`[机证]` = Lean 4.24.0 独立零信任核验通过；`[已证]` = Rust/CUDA 可执行验证全通过；`[实测]` = CPU/GPU 实跑观测；`[证伪]` = 明确推翻过强猜想或天真路线；`[开放]` = 尚未闭合的纯数学前沿义务。

---

## v4.10 核心里程碑速览（Sprint 42：220/220 零 `sorry` 机证库突破 25,000 定理 + 纯语义单峰律 `osc_ff ≤ 1` + 语义商 `SemStCAS ≤ 2`）

1. **统一 220 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`，`[机证]`）**：
   - 共 **`220` 模块 / `755,984` 行 / `19,836` 条公开 + `5,493` 条私有 = `25,329` 条机证定理**（正式跨过 **25,000 条机证定理**大关！），纯 `Init`/`Std` 零 Mathlib（**`191` 独立模块 + `29` 活体上游 `s8s10-bookkeeping` 桥接**），离线一键 `verify_all_220.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.10 新增 6 大独立模块（Sprint 42：`+9,171` 行，`+440` 公开 / `+1` 私有 = `+441` 总定理；Boss 1 尚未无条件封顶，按规则 Minor `+0.1`）**：
     - **两大纯语义核心突破（`42A` + `42D`，`[机证]` + `[实测]`）**：`42A`（`SemanticPMaxGrowthHunter.lean`）跨 `557/557` 次闭 UTLC 跑次发现所有 `[F, F]` 交换子 100% 满足纯语义单峰律 **`osc_ff ≤ 1`**（48 怪兽族 `P_max_ff ≤ 9`，进化冠军仅 `18`，而 `BFLW_QBF` 飙至 `8 → 16 → 32`）；`42D`（`SemanticQuotientStCASProof.lean`）查明 `NestSZ3_d` 整条线性 `syn_StCAS = 2..6` 链计算的竟是同一个群元 `g_8 ∈ [F, F]`，在语义商 DAG `D / ≡_F` 上建立 **`SemStCAS`** 并机证 `SemStCAS ≤ StCAS_piece`、无条件 `R_cm = 0`、`SemStCAS = O(log u) ⇒ DetQuasiPolyRAM` 及无限分离 `theorem_nestSZ3_separation`，全 `41E` 红队压回常数 **`SemStCAS ≤ 2`**（vs `BFLW` 线性飙升 `4 → 5 → 6`）。
     - **语义势能、层级 SLP 分段、Belk–Brown 几何与三体制分离（`42B, 42C, 42E, 42F`）**：`42B`（`SemanticBreakpointSumPotential.lean`，`3,673` 行、`237` 定理）在 `PAHomeo` 上机证 `20/25` 条 `ERA+DEMAND` 规则严格不放大（`ΔΦ_bp ≤ 0`）并诚实隔离 6 条复制规则；`42C`（`SemanticLadderPieceCountProof.lean`）机证原始 `P_max` vs `P_lad` 指数分离并 `[证伪]` 扁平 1D `P_lad`（确认需层级/SLP 分段数）；`42E`（`BelkBrownSemanticWidthProof.lean`）机证 Belk–Brown 森林图约化次可加律，分离闭 UTLC **1D 深藤蔓**与 `BFLW` **常深度指数灌木**；`42F`（`SemanticPLadBoss1Trichotomy.lean`）机证 3-way 语义 Boss 1 三体制无空虚分离与统一收束主定理。
   - **完整保留 v4.2–v4.9 全部 `214` 模块（零字节改动）**：含 Sprint 41（`41E` `NestSZ3_d`/`Comm4_Sq` 终结 3/4 语法代理且 `P_max = 8` 恒定、`41C` `dup_lam` 非反向传递免疫 `0/3,648`、`41F` 25 规则具体 `PieceDAG` 主桥、`41A/41B/41D`）、Sprint 40（Boss 2 $\Omega(u^{3/2})$ 下界堡垒 100% 竣工：`40D` `Model_LocalPieceEval + BiDirMiM`、`40E` `Model_ReassocEval` 与 7 级严格分离、`40F` $d=2$ 帕累托最优；`40C` `B68_Flip` 全调度证伪 `NoCaseA_NonIdAb0Beta`；`40A` 节点势能证伪；`40B` 双通道分解）、Sprint 39（`39F` `App_C1_SZ3` 证伪 `StCAS_piece ≤ 1` + 免 `M6` `GenPhiOK B` 5 次多项式反救、`39E` 唯独 `beta` 翻定向、`39D` `open0` `caseB` 保持与 `SELF_SUB I` 证伪、`39A–39C` `AltRec 4.55×`/`DoubleConj 9.63×` 与 `AltS1` 100% 调度无关）、Sprint 38（`38A` 逐边不可能 + 2-bit Kirchhoff 势能、`38B` `termMRef` 证伪、`38C` $O(\log u)$ `DetQuasiPolyRAM`、`38E` `ORLC38` `3.45–8.26×` / `17.5×` beta / `35.1×` `sh=0` 回路、`38G` `11,783` 次零 KR `MatrixSLP`、`38H` `UTLC-CG2`）、上游 [PR #27](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition/pull/27)、2-hole `MatrixSLP`（`37J`）、Schreier 图 Følner 顺从性（`37M`）、[PAPER_B_BLUEPRINT.md](./docs/PAPER_B_BLUEPRINT.md)（`37O`）、全闭 UTLC 无条件 `allLAPP` `O1–O4` 大满贯（`36K`）、`T5` 证伪（`36I`）、无条件 `R_cm=0`（`36B`/`36M`）、$\mathrm{Stab}_F(1)\cong F\times F$（`36O`）、零 Mathlib Razborov (1992) `R_{1/3}(DISJ_k)=Ω(k)` 与五支柱 `GrandUnifiedBKMathTheory.lean`（`35X`）。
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

- **Sprint 31–42 十二轮总报**：**[Sprint 42（6 路 Boss 1 语义新范式总攻总报）](./docs/sprint42_6track_semantic_boss1_synthesis.md)** · [Sprint 41（6 路 Boss 1 总攻与语义范式大转向总报）](./docs/sprint41_6track_boss1_siege_synthesis.md) · [Sprint 40（6 路 Boss 1 排雷 + Boss 2 下界堡垒总报）](./docs/sprint40_6track_boss1_and_lowerbound_fortress_synthesis.md) · [Sprint 39（6 路范式跃迁总报）](./docs/sprint39_6track_paradigm_shift_synthesis.md) · [Sprint 38（8 路纯 Boss 外科手术总报）](./docs/sprint38_8track_boss_kill_synthesis.md) · [Sprint 37（16 路双峰顶总攻总报）](./docs/sprint37_16track_dual_summit_synthesis.md) · [Sprint 36（24 路终局总报）](./docs/sprint36_24track_dungeon_endgame_synthesis.md) · [Sprint 35 (24 路大一统)](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 34 (12 路)](./docs/sprint34_12track_master_synthesis.md) · [Sprint 33 (10 路)](./docs/sprint33_10track_master_synthesis.md) · [Sprint 32 (10 路)](./docs/sprint32_10track_master_synthesis.md) · [Sprint 31 (10 路)](./docs/sprint31_10track_master_synthesis.md)
- **旗舰引擎与实机 GPU / RTL 报告**：[**`in4in_gpu_slab_rs v0.7.0`**](./docs/in4in_gpu_slab_v07_report.md) · [`in4in_gpu_slab_rs v0.6.0`](./docs/in4in_gpu_slab_v06_report.md) · [`in4in_gpu_slab_rs v0.5.0`](./docs/in4in_gpu_slab_v05_report.md) · [RTX 4080 CUDA `v0.3`](./docs/cuda_full_device_v03_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **论文与发表蓝图**：[Paper A 机证发表蓝图](./docs/PAPER_A_BLUEPRINT.md) · [Paper B 机证发表蓝图](./docs/PAPER_B_BLUEPRINT.md) · [9 页 POPL 风格论文初稿 PDF](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
