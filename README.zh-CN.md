# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.2）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **最新总报（Sprint 31–34）：** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md)

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

> **严格认知标签**：`[机证]` = Lean 4.24.0 独立零信任核验通过；`[已证]` = Rust/CUDA 可执行验证全通过；`[实测]` = CPU/GPU 实跑观测；`[证伪]` = 明确推翻过强猜想或天真路线；`[开放]` = 尚未闭合的纯数学前沿义务。

---

## v4.2 核心里程碑速览（Sprint 31–34 全面合入）

1. **统一 127 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`，`[机证]`）**：
   - 共 **`127` 模块 / `415,105` 行 / `9,715` 条公开定理（`13,050` 总计）**，纯 `Init`/`Std` 零 Mathlib（**`105` 独立模块 + `22` 活体上游 `s8s10-bookkeeping` 桥接**），离线一键 `verify_all_127.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.2 新增 39 大模块（Sprint 31–34：`26` 独立 + `13` 活体上游桥接）核心突破**：
     - **全 UTLC `DetPolyRAM` 4 路互斥独立闭合矩阵与红队精炼**：`S8S10ReachableStrictFFInduction.lean`（25 规则归纳 `maxStrictDepth ≤ 2 + K`）、`S8S10SameSlotOverlapInduction.lean`（8 规则无条件归纳 `max_ovNE_C = 1`）、`PlanarBoxWindingTopologicalK.lean`、`UTLCCompensatedBetaSharpBoundary.lean`（`5,652` 组红队 `K=0` 零破防）、`S8S10SharedDAGSelfAmpBarrier.lean`、`UnifiedUTLCPolyRAMBridge.lean`、`PolarizedBoxParenthesisDepthLaw.lean`、`BetaStrippingDiamondDepthLaw.lean`、`LogLogDepthQuasiPolyToPolyRAM.lean`；以及 Sprint 34 铁血红队证伪与收窄：`GoIContextSemanticsSiblingBound.lean`（`[证伪]` 朴素单栈 LIFO；`[实测]` GAL92 0 层双边 LIFO `161/161`）、`BetaFirstNoStrippingInduction.lean`（`[证伪]` `beta_first` `d_align=O(1)`；`[实测]` `fifo` `260/260` 零破口）、`LinearLogicBoxResonanceBound.lean`（`[证伪]` 朴素 `R_cc=O(1)`；`[实测]` `532/532` `R_zz=0 & R_ca≤1`、`[机证]` `d_fb≤1 ⇒ 4 次 DetPolyRAM`）、`DirectWsemSubadditivePotential.lean`（梯子压缩 `W_sem^FG ≤ 7` vs `BFLW 17→38→77`）。
     - **在线 `O(log|D|)` 语法压缩（`U4` 闭环）与 7 层硬件模型分离/下界总谱**：`LogDHeightCompressedGrammar.lean`、`TopTreeOlogDGrammarConcat.lean`（2-孔 `Context2SLP` 打破无 4 次幂 `Fibonacci_1000` `998→14` 与无立方 `ThueMorse_1000` `1000→13`）、`OnlineMatrixSLPConcatPotential.lean`（100% 确定性在线增量 `MatrixSLP` 闭合 `U4`）、`TightSubLogAndTwoSidedDisjLB.lean`（**零 Mathlib 纯 `Nat` 从零机证完整 Razborov (1992) 双边误差 `R_{1/3}(DISJ_k) = Ω(k)`** 及 Monte Carlo 探针下界 $\Omega(k/\log N)$）、`UTLCInfoPerStepDichotomy.lean`、`Layered2DSLPOnlineEvalLB.lean`（批量 `Q`-查询 $\Omega(Qk/\log N)$ + **`PerNodeMemo ⊊_{Ω(√u/log u)} W1`**）、`OrbitJumpSubDAGNearLinear.lean`、`OneHoleContextTopTreeEval.lean`、`LiftHomomorphic2DSLPTransducer.lean`、`DyadicSubtreeEndoTransducer.lean`、`SymbolicBitEvalAltS1Collapse.lean`（混合极性梯求值提速 `527.1×` + 解剖 `AltS1` `+38` 语法自重复）、`AltS1ScheduleAndW1Hardness.lean`（`[证伪]` 调度假象 + $d$ 维 `PerNodeMemo` $\Omega(u^{1+1/d})$）、`GlobalUTLCComplexityTightGap.lean`（4 路闭合矩阵 + 7 层分离 + **`W2-Pure ⊥ PerNodeMemo` 双向不可比** + 3 前沿纯 `Prop` 总归约）。
     - **活体上游 `s8s10-bookkeeping` 13 大新桥（`+185,541` 行）**：
       - **全局 `∀t` `O1` Church-Rosser 合流**：`UpstreamO1O4GlobalCommConfluence.lean` 对**任意闭 UTLC 项 `∀t` 与任意放置 `∀A`** 在 `FrontCopyFanHistory.compareRequests` 下无条件机证完整 `k`-vs-`m` 合流、调度无关性与统一停机！
       - **无限制头部与任意深度 $\lambda$ 下 `O4` 逆 $\beta$ 展开**：`UpstreamO1O4NonIdCommClosure.lean`、`UpstreamO4GeneralExpansionBridge.lean`、`UpstreamO4GeneralDupExpansion.lean` 闭合任意 `M.Scoped 1 × N.Closed`（含任意嵌套 `.dupNeg` 共享树）与任意深度 $\lambda x_1\dots\lambda x_e$ 下 $\beta$ 展开。
       - **`O2/O3` 自嵌套 $\beta$ 与静态无界结构不变量**：`UpstreamO2O3StackIndexedBeta.lean`、`UpstreamO2O3UnbalancedStackBeta.lean`、`UpstreamO2O3ArgSelfNestedBeta.lean`（`argAway=false`）、`UpstreamO2O3GlobalInvariantBridge.lean`（`bodyAway=false` + `StaticStackSafeNet` 零 `decide` 拿下 3 无限族）。
       - **7 支柱全义务端到端大闭环（`O1+O2+O3+O4+B2+B3(10/10)+B5-W2 NearLinearRAM c=1`）**：`UpstreamPolMixOracleBisim.lean`、`UpstreamPolMixCompressedRAM.lean`（RLE `StackArena` 将动态 `POL_MIX` 无条件升至 `NearLinearRAM (c=1)`）、`UpstreamPolMixUniversalBisim.lean`（`∀k : Nat` 任意代 `Omega` 双模拟）、`UpstreamO1O2O3UnifiedContract.lean`、`UpstreamPolMixGeneralBisim.lean`（全 12 规则共存 `.dupPos` `DelimiterBalancedPolMix` + 四族 7 支柱全闭环）。
2. **旗舰零 `unsafe` 平铺 Slab 引擎 `engines/in4in_gpu_slab_rs`（`v0.5.0`，`#![forbid(unsafe_code)]`，`0` 外部依赖，`0` 警告，`27/27` 测试 PASS `[已证]`/`[实测]`）**：
   - 全部 10 个 GPU/ASIC POD 结构体字节宽位级不变（`L0Slot=32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot=64B`、`IOMsg=32B`），28 项预分配容量零堆增长、零泄漏。
   - 融汇 `v0.4.0`（`32B` `L0BkSlot` `base_pt_idx` + `head64` 单周期快径、`CtlOrbitTable` + 双向 `ZEntry`、镜像感知折叠 + 2 路无锁 `CtlCancelTable`）与 `v0.5.0` 三大理论转化升级（`64B` `L1RopeSlot` 原位 `O(1)` 前导零跳过、Flat-Slab Myers `LeftSpineJump` `Fibonacci_500 ≤ 24` 跳、`SchedPolicy::BetaFirst`）。
   - **实测战果**：`tests_eal`（`532/532`，零 L1 分配）、`tests`（`1,197/1,197`，`651.56M` L1 步，较 `v0.4.0` `-4.19%`、较 `v0.3.0` `-17.3%`）、`uni.blc` Tower-2（`50/50`，`333.07M` L1 步，较 `v0.4.0` `-5.02%`、较 `v0.3.0` `-48.1%`）、`Comm4_Sq(3)` 4T `BetaFirst` 较 `v0.4.0` 同会话提速 **`2.26×`**（`peak_l0` 骤降 `2.37×`）、`SqAltF0F1(6)` 4T 提速 **`1.26×`**（L1 `-10.1%`）、`DoubleConj_m(8)` 亚 10ms（`v0.4.0` 静载 `9.45 ms`，`v0.5.0 BetaFirst` L1 再降 `-9.7%` / 同会话快 `1.36×`，`lcpC ~ m^{2.10}`）、`AltB68B0101_S1(8..16)` L1 降 `-3.5%` 至 `-16.8%`（`m=16` 跳过 `13,986` 条左脊边）、`Omega(200k)` 严 $O(1)$ 零泄漏。详见 [docs/in4in_gpu_slab_v05_report.md](./docs/in4in_gpu_slab_v05_report.md)。
3. **实机 RTX 4080 全设备零主机往返 CUDA `IN4IN-HW v0.3`（`engines/in4in_cuda_v03`，`nvcc 12.8 -arch=sm_89`，`/W4` `0` 警告，`11/11` POD `static_assert` `[实测-GPU]`）**：
   - 批量 `Omega(65,536×1,000)` 达 **`1.758 GIPS` / `788.1 GB/s`**（较 `v0.2` `+10.1%`，`100%` 合并访存），`C2 C2 → C4` **`0.95 ms`（`84.2×` 提速，`IO=0`）**，**`DoubleConj_m(4..8)` 100% 全设备零主机往返跑通（`m=8` 仅 `461.2 ms`，精确 `C8` 范式）**，`34/34` 非 EAL + `532/532` `tests_eal` 位级一致 + 全 Slab `0` 泄漏（`Omega(100k)` `IO=0`、`ze=0`、`peak_ropes` 暴降 `83.8×`）。详见 [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md)。
4. **可移植 Vulkan 1.3 / SPIR-V 与 IEEE 1800-2017 SystemVerilog RTL（`engines/in4in_vulkan_spirv_rtl`）**：
   - `6/6` 着色器通过 `spirv-val --target-env vulkan1.3`，RTX 4080 Vulkan 实机 **`1.8004 GIPS`**；5 模块 `1,672` 行可综合 RTL + 零 `unsafe` 周期级仿真器（`35,277` 条 SVA 全过）。

---

## 推荐阅读路径

- **Sprint 31–34 四轮总报**：[Sprint 34 (12 路)](./docs/sprint34_12track_master_synthesis.md) · [Sprint 33 (10 路)](./docs/sprint33_10track_master_synthesis.md) · [Sprint 32 (10 路)](./docs/sprint32_10track_master_synthesis.md) · [Sprint 31 (10 路)](./docs/sprint31_10track_master_synthesis.md)
- **旗舰引擎与实机 GPU / RTL 报告**：[`in4in_gpu_slab_rs v0.5.0`](./docs/in4in_gpu_slab_v05_report.md) · [RTX 4080 CUDA `v0.3`](./docs/cuda_full_device_v03_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **9 页 POPL 风格论文初稿 PDF**：[docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
