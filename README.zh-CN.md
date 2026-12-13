# `s8s10-cdd101` — 局部、调度无关的 S8S10 最优 $\lambda$-规约 Bookkeeping 候选体系（v4.0）

> **English README:** [README.md](./README.md) · **9 页 POPL 风格论文初稿 PDF：** [docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf) · **最新三轮总报：** [Sprint 25 上下界](./docs/sprint25_bounds_synthesis_zh.md) · [Sprint 26 前沿](./docs/sprint26_in4in_frontiers_synthesis_zh.md) · [Sprint 27 GPU-IN4IN 与零缺口 W3](./docs/sprint27_master_synthesis_zh.md)

`s8s10-cdd101`（Candidate 101）是我们在极化 10 标签交互网 **S8S10**（`lam`, `app`, `lapp`, `frc`, `nfrc±`, `dup±`, `era±`）上推进**高效、严格局部、调度无关的完整无类型 $\lambda$-演算（UTLC）最优规约 Bookkeeping（BK）算法**的研究成果仓，衔接前置形式化仓库 [Flatency/lamping-formalization](https://github.com/Flatency/lamping-formalization) 与 [Flatency/interaction_nets_s8s10_bookkeeping_proposition](https://github.com/Flatency/interaction_nets_s8s10_bookkeeping_proposition)。

---

## v4.0 核心里程碑速览

1. **GPU / LC-IC 硬件友好平铺 Slab 无锁 S8S-CTL-IO 引擎 `engines/in4in_gpu_slab_rs`（`v0.1.0`，`#![forbid(unsafe_code)]`，`0` 外部 crate，`0` 警告，`7/7` 测试）**：
   - 参考 S8S 原 IO / CTL IO，彻底清除热路径 `Arc`/`Box`/`Mutex`/`RwLock`/`Condvar`/`HashMap` 与运行期堆分配：全部采用编译期强校验定宽 POD `u32` Slab（`L0Slot = 32B`、`L1RopeSlot/L1BitSlot/BigLimbSlot = 64B`、`IOMsg = 32B`）+ 无锁 CAS `CTL_MEMO`/`CTL_TRANS`/`CTL_DROP` + ABA 代际 `CTL_ERA` + Vyukov 无锁 MPMC `IO_PAIR`/`IO_BETA` + **`32/64`-lane GPU Warp 批量无冲突派发**。
   - **`Comm4_Sq(3)`（$2.87\times 10^{47}$ bit）4T 仅 `1.04 s`（反超 `in4in_v02` `2.0×`、反超单体 `v3.6` `2.4×`、`Warp(32)` 平均占空比 `41.0%`、峰值满载 `32/32`）**；`SqAlt(5)` `140.5 ms`（快 `9×`）；`FC6/FC10` `1.96/3.22 ms`；`RC2^40` `1.74 ms`（快 `9.6×`）；`Omega(100k)` `70.4 ms`（峰值恒定 `12` L0 + `16` Rope 槽、零泄漏）。
2. **两台旗舰引擎正式收敛：`engines/in4in_fused_rs`（`v0.3.0`，`0 unsafe`，`13/13`）+ `engines/pure_fplus_ls10_rs`（`v0.3.7`，`22/22`）**：
   - `in4in_fused_rs v0.3.0` 接入 Layer-0 32B 快启 + `DemandWalk` + `ClosedBox` + `RepMod`：**`tests_eal` 4T `1.99 ms`（反超 `v3.7` 的 `2.58 ms`、零 L1 格）**、`tests` **`1,196/1,197`**、`Tower-2` **`50/50`**（`29,369,050` 步逐提交一致）、`DeadFan(128)` 少 `3.18×` 层-1 求值、`Comm4_Sq(4)`（$8.45\times 10^{182}$ bit）30s 跑过 `1.12M` 步零泄漏；
   - `ls10_bk_rs_v37` 反哺周期取模 **`RepMod`** 后 **`FC20_4step`（$1.21\times 10^{24}$ bit）仅 `6.12 ms`**、`tests` `1,197/1,197`（`15.08 s` 4T）、`Tower-2` `50/50`（`4.71 s`）、`SqAlt(6)` `680 ms`、`Comm4_Sq(3)` `1.09 s`。
3. **统一 60 模块零 `sorry` Lean 4.24.0 机证库（`formalization/lean4/`）**：
   - 共 **`60` 模块 / `108,785` 行 / `3,888` 条公开定理（`4,291` 总计）**，纯 `Init`/`Std` 零 Mathlib（`57` 独立模块 + `3` 直连上游 `s8s10-bookkeeping` 实弹桥接模块），离线一键 `verify_all_60.ps1` 全通，`0` 错、`0` 警告、`0 sorry`、`0` 自定义公理、`0 native_decide`。
   - **v4.0 新增 25 大模块（Sprint 25–27）核心定理**：
     - **全内核零缺口攻克开放边界 #2**（`BinSelInKernelW3.lean`，`10,844` 行、`325` 公开定理）：在 Lean 4 内核 S8S10 操作语义上对**全部 $k \ge 2$** 归纳机证 `BIN_SEL_1(k, x)` 以 `u = 33k+26` 步停机为 100% 同构拓扑且严格仅有 `B = 4` 星区变化，**无条件推翻纯闭 UTLC 上的表示无关 `Model W3`**；
     - **非交换 Thompson 群 $F$ 带权并查集完整 $O(m\alpha(n))$**：同时覆盖 `findCompress`（`WeightedUFAndCertDAGBounds.lean`）与生产热路径 `findHalve`（`NonAbelianFindHalveAlpha.lean`，祖父节点缩放势能 `≤ m(4α(n)+5)`）及 Conjecture B 编译桥；
     - **并发 Actor 记忆化与 GPU 平铺 Slab Warp 语义**（`ConcurrentIN4INSemantics.lean` & `FlatSlabCTLIOIn4In.lean`）：机证物理非合流并发 `MemoCell`/CAS `CTL_MEMO` 满足强观察合流、ABA 防护零泄漏回收、`W=32/64` GPU Warp 并发等价任意串行排列及 `W×` Span 压缩；
     - **动态 Cell-Probe Chronogram 与普适线瓶颈二分**（`CellProbeChronogramAndRouting.lean`, `BRGOneBitAndUTLC.lean`, `UTLCCellProbeEscape.lean`）：机证 Fredman–Saks 1-bit $\Omega(N\log N/\log\log N)$、无挠 `Pure-F+` 1-bit `ANN`/`COMM` `BRG_k` 下界 vs 闭 UTLC 扇复制税坍缩，以及 `Model W3` 违背为超线性 `Model W1/W2` 下界的严格前提；
     - **代数闭包、断点次可加性、展开或边界二分与 `CertSize` 挽救主猜想 A**（`UTLCAlgebraicClosure.lean`, `PolyReconvergentWidthTheory.lean`, `BoxBoundaryDichotomy.lean`, `CertSizeBypassBTotal.lean`, `NonPeriodicSpineLaw.lean`, `UTLCCatType3Boundary.lean`）：机证仅 2 个 AST $\le 9$ 闭项即生成整个 Thompson 群 $F$、`#breaks(f∘g) ≤ #breaks(f)+#breaks(g)`、`Unfold-or-Boundary → PolyRAM`，并在 `DoubleConj_m` 打穿 `W=Θ(u³)`/`B_total=Θ(u⁴)` 后机证 `CertSize = O(u)` vs `B_total = Ω(u²)` 严格分离；
     - **直连上游实弹桥接**（`Candidate101UpstreamBridge.lean`, `UpstreamW2AndB3Advance.lean`）：实弹过编无界句柄 `RAMPotentialW2.Certificate (Nat → Nat → Nat)`、将 `B3` 推至 **`8/10`**，并首次严格推进上游 `O2/O3`（空绑定根部 `LAM × DUP-` 覆盖定理）。

---

## 推荐阅读路径

- **Sprint 25–27 最新三轮总报**：[Sprint 27 GPU-IN4IN 与零缺口 W3](./docs/sprint27_master_synthesis_zh.md) · [Sprint 26 前沿攻坚](./docs/sprint26_in4in_frontiers_synthesis_zh.md) · [Sprint 25 形式化上下界](./docs/sprint25_bounds_synthesis_zh.md)
- **9 页 POPL 风格论文初稿 PDF**：[docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf](./docs/The_Complexity_of_Optimal_Bookkeeping_zh.pdf)
- **最新旗舰工程与理论报告**：[GPU 平铺 Slab `IN4IN-HW`](./docs/in4in_gpu_slab_ctl_io_report.md) · [`IN4IN v0.3` + `LS10 v3.7` 收敛](./docs/in4in_v03_v37_convergence_report.md) · [全内核 `BIN_SEL_1` 零缺口 `W3`](./docs/binsel_inkernel_w3_report.md) · [上游 `W2`/`B3`/`O2` 实弹桥接](./docs/upstream_w2_b3_o2_report.md)

---

## 版权声明

**保留所有权利（All Rights Reserved）。** 本仓库为阶段性研究候选版本（`s8s10-cdd101`），仅供学术交流与审阅，暂不授予开源许可证。
