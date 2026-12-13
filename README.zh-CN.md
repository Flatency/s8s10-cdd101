# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.1）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **最新总报：** [Sprint 28 (14 赛道)](./docs/sprint28_14track_synthesis_zh.md) · [Sprint 29–30 (20 赛道)](./docs/sprint29_30_master_synthesis_zh.md)

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

---

## v4.1 核心里程碑速览（Sprint 28–30 全面合入）

1. **终极旗舰零 `unsafe` 平铺 Slab 引擎 `engines/in4in_gpu_slab_rs`（`v0.3.0`，`#![forbid(unsafe_code)]`，`0` 外部依赖，`0` 警告，`17/17` 测试）**：
   - 以**严格惰性触发（Lazy Trigger）**融合无界深度自由群边界 LCP 消去、共轭幂折叠、柱面后缀剥离与 `O(1)` 缓存 `base_pt_idx` 配对快径，完整保持全部 10 个 GPU/ASIC POD 结构体字节宽（`L0Slot=32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot=64B`、`IOMsg=32B`）与运行期零堆增长。
   - **全基准零回退且全面刷新纪录**：**`tests_eal`（532/532）4T `1.73 ms`（零 L1 分配）**、**`Comm4_Sq(3)` 跌破 1 秒达 `982 ms`（较 `ls10_v38` 快 `3.71×`）**、**`DoubleConj_m(4/5/6)` 压至 `5.45 / 10.01 / 25.12 ms`（较 `v0.2.0` 快 `60.5×`、较 `v3.7` 快 `1,521×`）**、`tests 1,197/1,197` 较 `v0.2.0` 再快 `1.085×`、`Tower-2` 较 `v0.2.0` 再快 `1.231×`、`Comm4_Sq(4)`（$8.45\times 10^{182}$ bit）`93.9k u/s`、`Omega(200k)` 严 $O(1)$ 零泄漏。
2. **两大真实硅片 GPU 后端 + 可综合 SystemVerilog RTL（`engines/in4in_cuda_v02` & `engines/in4in_vulkan_spirv_rtl`）**：
   - **RTX 4080 全设备零主机往返 CUDA `IN4IN-HW v0.2`**（`nvcc 12.8 -arch=sm_89`，`/W4` `0` 警告）：设备端无栈 Layer-1 `Pure-F⁺`/`Transport`/`RepMod`/`BigLimb` 内核 + Per-Warp 128B Bump-Arena（较全局 FreeList 提速 **`178.97×`**，合并访存 **`26.0% → 100.0%`**）；批量 `Omega(65k×1k)` 实测 **`1.596 GIPS` / `715.51 GB/s`**；批量 `tests_eal(65k)` `532/532` 位级精确；**非 EAL 全设备零主机往返 `21/21` 全通（含 72-bit GPU `BigLimb` `SqAltF0F1(5)`、`Comm4_Sq(1..2)`、`FC6/10`、`RC2^40`、`Omega(100k)`）且全部 8 个 Slab `0` 泄漏**。
   - **可移植 Vulkan 1.3 / SPIR-V + 可综合 IEEE 1800-2017 SystemVerilog RTL**：3 个 `OpMemoryModel Logical Vulkan` 着色器全部通过 `spirv-val --target-env vulkan1.3`，RTX 4080 Vulkan 实机批量 `Omega` 达 **`1.8004 GIPS`**（`1,268×` 单核 CPU）、无栈 L1 Oracle `92.04 M-evals/s`、`CTL_ERA` `139.05 Mops/s`；配套 5 模块 `1,672` 行可综合 RTL + 零 `unsafe` 周期级仿真器（`35,277` 条 SVA 全过）及 Alveo U280 FPGA / TSMC 5nm ASIC（`266.2 GIPS @ 55W`，`403×` RTX 4080 能效比）模型。
3. **统一 88 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`）**：
   - 共 **`88` 模块 / `181,369` 行 / `5,820` 条公开定理（`6,717` 总计）**，纯 `Init`/`Std` 零 Mathlib（`79` 独立模块 + `9` 活体上游 `s8s10-bookkeeping` 桥接），离线一键 `verify_all_88.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.1 新增 28 大模块（Sprint 28–30）核心突破**：
     - **首次非 EAL 猜想 A 无条件闭环**（`FixedOrderSTLCNearLinearBK.lean`）：在真正非 EAL 分层族（内嵌参数化 `∀k` `RC2^k`/`BIN_SEL_1`/`C2 C2` 零空洞见证）上无条件机证确定性 $O((n+u)\log^c(n+u))$ Word-RAM 界及 `STLC_k+fix` 反馈相变；
     - **四条确定性 `PolyRAM` 与在线重压缩桥梁**：`CanonicalSemWidthPolyRAM.lean`（最小规范 `W_sem` 唯一性及 `W_sem ≤ poly(u) ⇒ PolyRAM`）、`S8S10NoCommSelfResonance.lean` & `S8S10BetaDriftNoDeepFF.lean`（25 规则 Kirchhoff 律 + 镜像终端汇 `RStrict ≤ 2`）、`GoIFanCrossingInvariants.lean` & `SameSlotNonEmptyCrossingLaw.lean`（空推槽位排斥 + 同槽前缀锥不交加性律，消去全局 `cPf`）、`CompactMaterializationCertSize.lean`、`OnlineNonMirrorRopeBalance.lean`、`OnlineJezRecompressionPotential.lean`（100% UID 命中在线 Jeż `Bit-RLSLP` + 4 分量双势能 $\Psi$）；
     - **完备下界与模型分离谱系**：`ModelW2VsW1Separation.lean` & `BKWorkloadW2Separation.lean`（真实 1-bit `Pure-F⁺` BK 负载 `W2-Pure ⊊_{Θ(log N)} W2-IO =_Θ W1`）、`CompressedWordCellProbeBounds.lean`（精确 $w=\Theta(\log N)$ 相变、$p$-pass 割与 Las Vegas 交换子 `DISJ_k` 探针下界）、`UTLCRoutingAbsorptionBarrier.lean`（度数-3 路由税/复制税/作用域槽位偏移屏障）、`BFLWReachabilityObstruction.lean`（4 层编译器第 3 层漂移/展开二难）、`DynamicObservableBKQuotient.lean`（5 层商严格谱系 `L1 ⊊ L2 ⊊ L3 ⊊ L4 ⊊ L5` 与不可逆调度无关 History GC）；
     - **上游 `s8s10-bookkeeping` 6 大活体新桥（`32,974` 行）**：`UpstreamB3FullClosure.lean`（`B3 10/10`）、`UpstreamPureFPlusOracleBridge.lean`（活跃 `BipolarAF` 管理器 + `10/10 Refinement` + 5 大规范族 `pureFPlusOracle = refOracle`）、`UpstreamO2O3NonVacuous.lean` & `UpstreamO2O3KeyedCommBeta.lean`（带键 `COMM` + 活跃 `.dupPos` $\beta$ + 25 步全网 `O3` `C2 C2 → C4`）、`UpstreamO1O4Advance.lean` & `UpstreamO1O4GeneralDuplicating.lean`（参数化 `∀n≥2` `churchId n`/`selfSpine k` `O4` + 分支扇树与 `church22Spine n` `O1`），以及 GPU 弱内存模型机证 `WeakMemGPUSlabCTLIO.lean`。

---

## 推荐阅读路径

- **最新两轮总报**：[Sprint 29–30 (20 赛道) 联合总报](./docs/sprint29_30_master_synthesis_zh.md) · [Sprint 28 (14 赛道) 联合总报](./docs/sprint28_14track_synthesis_zh.md) · [Sprint 27 GPU-IN4IN 与零缺口 W3](./docs/sprint27_master_synthesis_zh.md)
- **新引擎与真实 GPU / RTL 技术报告**：[`in4in_gpu_slab_rs v0.3.0`](./docs/in4in_gpu_slab_v03_report.md) · [RTX 4080 全设备 CUDA `v0.2`](./docs/cuda_full_device_v02_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **9 页 POPL 风格论文初稿 PDF**：[docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
