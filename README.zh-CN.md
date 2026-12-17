# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.4）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **Paper A 机证发表蓝图：** [docs/PAPER_A_BLUEPRINT.md](./docs/PAPER_A_BLUEPRINT.md) · **最新总报（Sprint 31–36）：** [Sprint 31](./docs/sprint31_10track_master_synthesis.md) · [Sprint 32](./docs/sprint32_10track_master_synthesis.md) · [Sprint 33](./docs/sprint33_10track_master_synthesis.md) · [Sprint 34](./docs/sprint34_12track_master_synthesis.md) · [Sprint 35](./docs/sprint35_24track_grand_math_synthesis.md) · **[Sprint 36（24 路终局总报）](./docs/sprint36_24track_dungeon_endgame_synthesis.md)**

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

> **严格认知标签**：`[机证]` = Lean 4.24.0 独立零信任核验通过；`[已证]` = Rust/CUDA 可执行验证全通过；`[实测]` = CPU/GPU 实跑观测；`[证伪]` = 明确推翻过强猜想或天真路线；`[开放]` = 尚未闭合的纯数学前沿义务。

---

## v4.4 核心里程碑速览（Sprint 36：全闭 UTLC `allLAPP` `O1–O4` 大满贯 + `T5` 证伪与 `maskRead` 修复 + 无条件 `R_cm=0` + `in4in_gpu_slab_rs v0.6.0`）

1. **统一 174 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`，`[机证]`）**：
   - 共 **`174` 模块 / `690,731` 行 / `17,229` 条公开 + `5,423` 条私有 = `22,652` 条机证定理**，纯 `Init`/`Std` 零 Mathlib（**`145` 独立模块 + `29` 活体上游 `s8s10-bookkeeping` 桥接**），离线一键 `verify_all_174.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.4 新增 23 大模块（Sprint 36：`19` 独立 + `4` 活体上游桥接，`+134,953` 行，`+3,639` 公开 / `+4,778` 总定理）核心突破**：
     - **全闭 UTLC（含正规化项与发散项！）`allLAPP` 大满贯（`UpstreamO1O4GrandSlamContract.lean`，`36K`）**：
       - 借助精确物理 `LAM × APP` 守恒律 `allLAPP_betaCount_eq_loSteps`，对**全部闭 UTLC 项（零正规化前提！）**无条件机证 `Halts compareRequests (refInit allLAPP t) ↔ ∃ v, t.NormalFormOf v`，一举闭合上游全部四项公开发表义务 **`O1 + O2 + O3 + O4`**（覆盖全部四个上游观察器），并直连实时零开销物理机 `FrontCopyMachine.implementation`（`allLAPP_physical_machine_grand_slam`）！
     - **构造性 `T5` 证伪上游混合 Placement `Contract/O3` 与 `maskRead` 修复（`36I`）+ Placement 三元配属（`36L`）+ `POL_MIX` 11/12 无条件闭合（`36J`）**：
       - **`36I`** 在具体闭项 **`T5`** 上机证 `upstream_contract_unsatisfiable` 与 `upstream_O3_refuted`，建立严格 4 级读回分层 `ReadsRoot ⊊ stackRead ⊊ withScopes ⊊ maskRead`（逐键 `maskRead` 同时读回 `T3` 与 `T5`）并机证 `BoxScopedBalancedNet` 26/26 规则保持。
       - **`36L`** 机证任意 Placement 全局 `O1` 汇合与 $K\,(D^n\,I)\,\Omega \to I$ **三元配属定理**：`allAPP` 全调度发散、`allLAPP` 需指数 $12\cdot 2^n - 6n + 5$ 步，而 **`mixedArgGate` 仅需线性 `4n + 15` 步**！
       - **`36J`** 无条件闭合 11/12 规则族（含 Rule 8），给出 5 个实时上游反例划定 `CompPolMixMachine` 边界，并交付含 `SelfC2 → numeral 4` 的 3 条 7 支柱闭环。
     - **全 Thompson 群 $F$ 无条件 `R_cm = 0`（`36B`, `36M`）+ `495/495` `StCAS_piece ≤ 1` 红队（`36A`）+ 三路结构定理（`36C`, `36D`, `36N`）**：
       - `36B` 与 `36M` 独立无条件机证对全部 $g, h \in F$ 恒有 $P(g\circ h)+1 \le P(g)+P(h)$（`R_cm_piece = 0` 永久化）：单靠 `StCAS_piece ≤ 1` 即推 4 次 `DetPolyRAM`，单靠 `StCAS_piece = O(\log u)` 即推 `DetQuasiPolyRAM`！
       - `36A` 证伪局部 Z-trie 采样版同时在全部 **`495 / 495`（100%）**闭 UTLC 5 调度跑次证实精确 `StCAS_piece ≤ 1` 无破口（vs `BFLW` `6→8→9`）；`36N` 对全部强正规化项无条件证 `StCAS(M) ≤ r_min(M)`；`36C` 将 6 次 `DetPolyRAM` 归约至单一 `Open_S8S10_PathLegality`。
     - **`AltS1` 子槽局部 `id` 级联解剖与二进前缀钥匙（`36E`）、`BetaQuery` 半空间对偶压至 $\Theta(u)$（`36G`）、$\mathrm{Stab}_F(1) \cong F \times F$（`36O`）与终局大一统（`36F, 36H, 36P, 36R–36X`）**：
       - `36G` 通过 $(U\cdot V)(o)\le o \iff U(o)\le V^{-1}(o)$ 将 `AltS1` `BetaQuery` 打穿至精确线性 $\Theta(u)$（`5.61×` 提速）；`36E` 揭示 `PairQuery` $\Theta(u^{3/2})$ 的真因为子槽微区间 $[0, 2.25-2^{-t})$ 上的局部 `id` 包装级联（活跃核心正规化将 `Q_active_core` 直接砸至精确 $\Theta(u)$，给出 `v0.7.0` 精确二进前缀支撑界 `[lo_dy, hi_dy)` + 局部 `id` 转发别名钥匙）；`36O`（`6,526` 行 / `389` 定理）显式机证 $\mathrm{Stab}_F(1)\cong F\times F$ 与陪集双射；`36W` 机证 Paper A 6 阶段发表蓝图；`36X` 给出最终 2 枚峰顶宝石归约。
   - **完整保留 v4.2–v4.3 全部 `151` 模块（零字节改动）**：含全局 `O1`/`O4` 闭合、零 Mathlib 纯 `Nat` Razborov (1992) 双边误差 `R_{1/3}(DISJ_k)=Ω(k)`、在线 `MatrixSLP` 闭合 `U4` 与五支柱 `GrandUnifiedBKMathTheory.lean`（`35X`）。
2. **旗舰零 `unsafe` 平铺 Slab 引擎 `engines/in4in_gpu_slab_rs`（`v0.6.0`，`#![forbid(unsafe_code)]`，`0` 外部依赖，`0` 警告，`32/32` 测试 PASS `[已证]`/`[实测]`）**：
   - 全部 10 个 GPU/ASIC POD 结构体字节宽位级不变（`L0Slot=32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot=64B`、`IOMsg=32B`），29 项预分配容量零堆增长、零泄漏。
   - 零字节增量融汇 Sprint 35 三大数学突破：**`35H` `sh_∞` 同调 `O(1)` `COMM` 秒杀**（塞入 `L1RopeSlot.kind_depth` 第 31 位）、**`35I` 精确超度量 `DyadInt`/`BBox` `Beta` & `COMM` 早退**、**`35L` 尾迭代惰性包装剥离 + 平铺 2 路无锁 `CtlCoreJetTable`**。
   - **实测战果（`v0.6.0` vs `v0.5.0` 同会话对打）**：`tests_eal`（`532/532`，零 L1 分配）、**`tests`（`1,197/1,197`，`390.37M` L1 步，较 `v0.5.0` 暴降 `-40.1%`，非限频墙钟 `9.34s` 提速 `3.82×`）**、`uni.blc` Tower-2（`50/50`，墙钟 `-7.9%`）、`Comm4_Sq(1..3)`（L1 `-51.5% / -34.3% / -13.7%`）、`SqAltF0F1(6)` 4T（L1 `-10.3%`）、`DeadFan(4..128)`（L1 `-33.9% ~ -11.1%`）、`AltB68B0101_S1(4..16)`（L1 `-31.0% ~ -8.0%`，`0` 误触发）、`Omega(200k)` 严 $O(1)$（L1 `-3.9%`，零泄漏）。详见 [docs/in4in_gpu_slab_v06_report.md](./docs/in4in_gpu_slab_v06_report.md)。
3. **实机 RTX 4080 全设备零主机往返 CUDA `IN4IN-HW v0.3`（`engines/in4in_cuda_v03`，`nvcc 12.8 -arch=sm_89`，`/W4` `0` 警告，`11/11` POD `static_assert` `[实测-GPU]`）**：
   - 批量 `Omega(65,536×1,000)` 达 **`1.758 GIPS` / `788.1 GB/s`**（较 `v0.2` `+10.1%`，`100%` 合并访存），`C2 C2 → C4` **`0.95 ms`（`84.2×` 提速，`IO=0`）**，**`DoubleConj_m(4..8)` 100% 全设备零主机往返跑通（`m=8` 仅 `461.2 ms`，精确 `C8` 范式）**，`34/34` 非 EAL + `532/532` `tests_eal` 位级一致 + 全 Slab `0` 泄漏。详见 [docs/cuda_full_device_v03_report.md](./docs/cuda_full_device_v03_report.md)。
4. **可移植 Vulkan 1.3 / SPIR-V 与 IEEE 1800-2017 SystemVerilog RTL（`engines/in4in_vulkan_spirv_rtl`）**：
   - `6/6` 着色器通过 `spirv-val --target-env vulkan1.3`，RTX 4080 Vulkan 实机 **`1.8004 GIPS`**；5 模块 `1,672` 行可综合 RTL + 零 `unsafe` 周期级仿真器（`35,277` 条 SVA 全过）。

---

## 推荐阅读路径

- **Sprint 31–36 六轮总报**：**[Sprint 36（24 路终局总报）](./docs/sprint36_24track_dungeon_endgame_synthesis.md)** · [Sprint 35 (24 路大一统)](./docs/sprint35_24track_grand_math_synthesis.md) · [Sprint 34 (12 路)](./docs/sprint34_12track_master_synthesis.md) · [Sprint 33 (10 路)](./docs/sprint33_10track_master_synthesis.md) · [Sprint 32 (10 路)](./docs/sprint32_10track_master_synthesis.md) · [Sprint 31 (10 路)](./docs/sprint31_10track_master_synthesis.md)
- **旗舰引擎与实机 GPU / RTL 报告**：[`in4in_gpu_slab_rs v0.6.0`](./docs/in4in_gpu_slab_v06_report.md) · [`in4in_gpu_slab_rs v0.5.0`](./docs/in4in_gpu_slab_v05_report.md) · [RTX 4080 CUDA `v0.3`](./docs/cuda_full_device_v03_report.md) · [Vulkan 1.3 SPIR-V & SystemVerilog RTL](./docs/vulkan_spirv_rtl_report.md)
- **论文与发表蓝图**：[Paper A 机证发表蓝图](./docs/PAPER_A_BLUEPRINT.md) · [9 页 POPL 风格论文初稿 PDF](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
