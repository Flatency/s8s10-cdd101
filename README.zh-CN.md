# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.3）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **最新总报（Sprint 31–35）：** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · **[Sprint 35（24 路大一统数学总报）](./docs/sprint35_24track_grand_math_synthesis.md)**

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

> **严格认知标签**：`[机证]` = Lean 4.24.0 独立零信任核验通过；`[已证]` = Rust/CUDA 可执行验证全通过；`[实测]` = CPU/GPU 实跑观测；`[证伪]` = 明确推翻过强猜想或天真路线；`[开放]` = 尚未闭合的纯数学前沿义务。

---

## v4.3 核心里程碑速览（Sprint 35：24 路大一统数学体系 + 上游 `O1/O4` 双全称闭合）

1. **统一 151 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`，`[机证]`）**：
   - 共 **`151` 模块 / `555,778` 行（突破半百万行！）/ `13,590` 条公开定理（`17,874` 总计）**，纯 `Init`/`Std` 零 Mathlib（**`126` 独立模块 + `25` 活体上游 `s8s10-bookkeeping` 桥接**），离线一键 `verify_all_151.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.3 新增 24 大模块（Sprint 35：`21` 独立 + `3` 活体上游桥接，`+140,673` 行，`+3,875` 公开 / `+4,824` 总定理）核心突破**：
     - **上游公共义务 `O1` 与 `O4` 全部实现无条件全称闭合（`UpstreamO4ArbitraryContextClosure.lean`，`35V`）+ 全称静态 `O2/O3` 与带符号 `zshift` 7 支柱闭环（`35U`, `35W`）**：
       - 继 `32H` 对全体闭 UTLC 项 `∀t` 无条件闭合 **`O1`** 全局 Church–Rosser 汇合后，**`35V`（`25,618` 行 / `434` 定理）无条件闭合了上游 `LampingFrozenCompleteness.ExpansionClosed`、`ReachableSourceReference.ExpansionClosed` 与全称完备性 `∀ {t v}, t.Closed → t.NormalFormOf v → O4Cert t v`**（同步打包 `O4 + O1 + Halts + DupPosFree + ReadsRoot v + CoversNeeded + FrozenHalt`）！
       - **`35U`（`19,722` 行 / `473` 定理）** 证明全 26 条原生规则无 `decide` 保持 `StaticStackSafeNet`、在真实物理机 `FrontCopyMachine` 上无条件闭环全体闭仿射/线性 UTLC 项，并将全称 `O2 + O3` 精确收束为单一纯 `Prop` 义务 `SharpRemainingStepObligation`。
       - **`35W`（`18,515` 行 / `534` 定理）** 引入带符号 `zshift` 群作用，证明 `∀ t refInit` 无条件满足 `DelimiterBalancedPolMix`，并在 $3^{|w|}$ 任意词架构上闭合全部 **7 支柱**（`O1+O2+O3+O4+B2(4,6,21)+B3(10/10)+B5-W2 NearLinearRAM c=1`）。
     - **铁血红队发现 371/371 零违例的 `StCAS ≤ 1` 与 $O(\log u)$ `QuasiPolyRAM` 指数放宽（`StaticRzzZeroAndRcaBound.lean`，`35G`）**：
       - 证伪 `R_zz=0`、`R_ca≤1` 与线性脊 `R_ca_sem≤1`，同时提炼出在全 5 调度 **`371/371`** 零违例的本质不变量 **`StCAS ≤ 1 & R_cm_sem = 0`**（vs `BFLW_QBF` `StCAS = 3→4→5`）；机证 `W_sem(i) ≤ B·(|D|+1)^{StCAS+1}`：**`StCAS ≤ 1 ⇒` 4 次 `DetPolyRAM`**，且 `DetQuasiPolyRAM` 门槛从 $O(\log\log u)$ 指数放宽至 **`StCAS = O(\log u)`**！
     - **`AltB68B0101_S1(m)` 几何神谕：节点局部 $\Theta(u^{3/2})$ 铁壁 vs 跨节点全局 `N_global_jet = Θ(u)` 与相对碰撞环 `N_rel_jet_loop = m + 9 = Θ(√u)`（`35L + 35H + 35J + 35K`）**：
       - `AltS1RelativeJetEntropyBound.lean`（`35L`）揭示所有节点局部缓存（`N_point`、`N_jet`、`N_shift_slope`）全被锁死于 $\Theta(u^{3/2})$，而**跨节点全局 1-喷流直降至精确线性 `N_global_jet = Θ(u)`**、**相对碰撞环 1-喷流坍缩至 `N_rel_jet_loop = m + 9 = Θ(√u)`**！
       - `CausalCollisionSpanLCDA.lean`（`35H`，7,081 次实碰撞）机证 100% 渐近移位同调守恒（`89.45%` `COMM` $O(1)$ 秒杀）与 100% `ANN` Tree-LCDA；`JointRelativeAffinePairEval.lean`（`35J`）定位 `AltS1` 单边 `BetaQuery` 占 `33.5%–44.2%`；`GrammarCompressedPQNormalForm.lean`（`35K`）将 `AltS1` 范式大小从 $6.8^m$ 压塌至多项式 $\Theta(m^3)$（`GeoPow` 将 $(x_0x_2)^{2^{30}}$ 压至 `4` 节点，求值击败 `OJ31 2.05×`）。
     - **超越 STLC 的定量非幂等交类型（`35R`）与 `STLC_k + fix` 7 级反馈精确相变（`35S + 35Q + 35T`）**：
       - `IntersectionTypeCopyRankBK.lean`（`35R`，`157` 定理）严格超越 STLC（覆盖不可赋 STLC 类型的自应用 $\delta_I,\delta_{C_2}$ 及无界盒嵌套 $\forall k\ge 2,\,C_k C_2$，$r(\Pi)\equiv 2$），为任意常复制秩强正规化无类型项机证无条件近线性 BK 上界 $O(2^r(n+u)\log^c(n+u))$！
       - `StratifiedFixpointPhaseTransition.lean`（`35S`）刻画 7 级反馈相变（1–5 级猜想 A、6 级 `Y30_nest` `DetPolyRAM`，机证 `DetPolyRAM ↔ 无 O(1) 7 级放大反馈`）；`FourInvariantExactImplications.lean`（`35Q`）给出 5 不变量 16 行真值表并证 `PolyBound(W_sem^FG) ⇔ PolyBound(‖J̄‖_lad)` 为唯一最弱充分条件；`ConfluentDualPotentialRAM.lean`（`35T`）构造性机证四分量 Word-RAM 势能 $\Psi$。
     - **完整五支柱大一统 BK 数学专著（`35A–35F, 35I, 35M–35P, 35X`）**：
       - 涵盖构造性极化匕首群胚 $\mathcal{B}_{\mathrm{S8S10}}$（`35A`）、断点 1-余循环 $J_g\in Z^1(F,\mathrm{Div})$ 与 $J\notin B^1$（`35B`，`298` 定理）、梯子商余循环（`35C`）、Girard–Regnier $\Lambda^*$ 忠实嵌入（`35D`）、全调度静态 GoI 执行公式不变性 $\mathrm{Ex}(G')=\mathrm{Ex}(G)$（`35E`，`8,043` 行）、纯 AST Hyland–Ong 0 层良括号可见性（`35F`）、2-进超度量 1-喷流层（`35I`，`260` 定理）、4 级在线分离 `PerNodeMemo ⊊ JetMemo ⊊ ShiftJetMemo ⊆ PairedW1` + Chronogram（`35M`）、预算可达层级 $\mathcal{W}\supset\mathcal{D}\supset\mathcal{R}_u\supset\mathcal{O}_u$（`35N`）、热带半环与 Newton 多边形对偶（`35O`，`343` 定理）、Cannon–Floyd–Parry + 双向 Fordham + Cheeger 扩张（`35P`，`228` 定理），并全部类型无缝合流于 **`GrandUnifiedBKMathTheory.lean`**（`35X`，`6,188` 行 / `241` 定理，总定理 `theorem_candidate101_grand_unified_bk_math_master`）。
   - **完整保留 v4.2 全部 `127` 模块（零字节改动）**：含零 Mathlib 纯 `Nat` 完整 Razborov (1992) 双边误差 `R_{1/3}(DISJ_k)=Ω(k)`、在线 `MatrixSLP` 闭合 `U4`、8 层硬件分离与 `W2-Pure ⊥ PerNodeMemo` 不可比性、全局 `∀t` `O1` 汇合等。
2. **旗舰零 `unsafe` 平铺 Slab 引擎 `engines/in4in_gpu_slab_rs`（`v0.5.0`，`#![forbid(unsafe_code)]`，`0` 外部依赖，`0` 警告，`27/27` 测试 PASS `[已证]`/`[实测]`）**：
   - 全部 10 个 GPU/ASIC POD 结构体字节宽位级不变（`L0Slot=32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot=64B`、`IOMsg=32B`），28 项预分配容量零堆增长、零泄漏。
   - 融汇 `v0.4.0`（`32B` `L0BkSlot` `base_pt_idx` + `head64` 单周期快径、`CtlOrbitTable` + 双向 `ZEntry`、镜像感知折叠 + 2 路无锁 `CtlCancelTable`）与 `v0.5.0` 三大升级（`64B` `L1RopeSlot` 原位 `O(1)` 前导零跳过、Flat-Slab Myers `LeftSpineJump` `Fibonacci_500 ≤ 24` 跳、`SchedPolicy::BetaFirst`）。
   - **实测战果**：`tests_eal`（`532/532`，零 L1 分配）、`tests`（`1,197/1,197`，`651.56M` L1 步，较 `v0.4.0` `-4.19%`、较 `v0.3.0` `-17.3%`）、`uni.blc` Tower-2（`50/50`，`333.07M` L1 步，较 `v0.4.0` `-5.02%`、较 `v0.3.0` `-48.1%`）、`Comm4_Sq(3)` 4T `BetaFirst` 提速 **`2.26×`**（`peak_l0` 骤降 `2.37×`）、`SqAltF0F1(6)` 4T 提速 **`1.26×`**（L1 `-10.1%`）、`DoubleConj_m(8)` 亚 10ms（`v0.5.0 BetaFirst` L1 `-9.7%` / 同会话快 `1.36×`）、`AltB68B0101_S1(8..16)` L1 降 `-3.5%` 至 `-16.8%`、`Omega(200k)` 严 $O(1)$ 零泄漏。详见 [docs/in4in_gpu_slab_v05_report.md](./docs/in4in_gpu_slab_v05_report.md)。
3. **实机 RTX 4080 全设备零主机往返 CUDA `IN4IN-HW v0.3`（`engines/in4in_cuda_v03`，`nvcc 12.8 -arch=sm_89`，`/W4` `0` 警告，`11/11` POD `static_assert` `[实测-GPU]`）**：
   - 批量 `Omega(65,536×1,000)` 达 **`1.758 GIPS` / `788.1 GB/s`**（较 `v0.2` `+10.1%`，`100%` 合并访存），`C2 C2 → C4` **`0.95 ms`（`84.2×` 提速，`IO=0`）**，**`DoubleConj_m(4..8)` 100% 全设备零主机往返跑通（`m=8` 仅 `461.2 ms`，精确 `C8` 范式）**，`34/34` 非 EAL + `532/532` `tests_eal` 位级一致 + 全 Slab `0` 泄漏。详见 [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md)。
4. **可移植 Vulkan 1.3 / SPIR-V 与 IEEE 1800-2017 SystemVerilog RTL（`engines/in4in_vulkan_spirv_rtl`）**：
   - `6/6` 着色器通过 `spirv-val --target-env vulkan1.3`，RTX 4080 Vulkan 实机 **`1.8004 GIPS`**；5 模块 `1,672` 行可综合 RTL + 零 `unsafe` 周期级仿真器（`35,277` 条 SVA 全过）。

---

## 推荐阅读路径

- **Sprint 31–35 五轮总报**：**[Sprint 35（24 路大一统数学总报）](./docs/sprint35_24track_grand_math_synthesis.md)** · [Sprint 34 (12 路)](./docs/sprint34_12track_master_synthesis.md) · [Sprint 33 (10 路)](./docs/sprint33_10track_master_synthesis.md) · [Sprint 32 (10 路)](./docs/sprint32_10track_master_synthesis.md) · [Sprint 31 (10 路)](./docs/sprint31_10track_master_synthesis.md)
- **旗舰引擎与实机 GPU / RTL 报告**：[`in4in_gpu_slab_rs v0.5.0`](./docs/in4in_gpu_slab_v05_report.md) · [RTX 4080 CUDA `v0.3`](./docs/cuda_full_device_v03_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **9 页 POPL 风格论文初稿 PDF**：[docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
