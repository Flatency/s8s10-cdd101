# Sprint 38（8 路纯 Boss 外科手术小队）诚实 0/1 战报

> **项目代号**：`Candidate 101` / `s8s10-cdd101`（保留所有权利 / All Rights Reserved）  
> **0/1 击杀总裁决**：**Boss 1 与 Boss 2 均未被无条件击杀（不升 Major `v5.0`，按规则自动 Minor `+0.1` 推送 `v4.6`）。**  
> **核心价值**：本轮彻底打破了所有“局部/逐边/分片表”捷径的幻想（包含 2 项重量级内核证伪与 1 项 0 公理不可能定理），同时 **`38E`（`ORLC38`）创下全基准历史最快纪录**（`AltS1` `3.45–4.25×`、`DoubleConj` `5.13–8.26×`、`AltS1 beta_ops` `17.5×`、`sh=0` 回路 `35.10×` 精确线性塌缩），并把两个 Boss 剩下的真障碍压到无路可退的精确核心。  
> **零信任独立验收**：全部 **8 / 8** 独立 Lean `4.24.0` 模块独立编译 **`EXIT=0 | outLen=0 | forb=0`**（新增 **`7,650` 行 / `279` 公开 + `6` 私有 = `285` 条定理**；注：主控复编时在 `38E` 捕获并顺手修正了 2 处 Lean 4.24 语法/warning 细疵后全绿通过）。累计语料达 **`196` 模块 / `727,153` 行 / `24,174` 条机证定理**。

---

## 一、Boss 1（全 UTLC `DetPolyRAM` / `DetQuasiPolyRAM`）0/1 战况

- **是否击杀？NO**——但本轮一口气排掉两条致命误区，把唯一活路精确显影：
  1. **`[机证]` 0 公理不可能定理（`38A`）**：因 `PA1 ∘ PA1` 自身即放大（`P=6`），**任何纯逐边不变量都不可能证出 `StCAS_piece ≤ 1`**（`theorem_no_local_per_wire_invariant_closes_stcas`）。取而代之的是 **2-bit Kirchhoff 节点势能 `φ ∈ {0, 1, 2}`**，精确封死全部 6 种放大器（`88/88` 零违例），唯一剩余子情形为 `OpenObligation_UTLC_CommutatorBirthPotentialAlignment`。
  2. **`[证伪]` + `[机证]` 7 步纯 `beta` 反例击穿 `37A` 版引理（`38B` + `38D` 合流）**：闭项 `termMRef`（25 节点、7 步纯 `beta`、零 `dup`/零 `era`）内核级证伪 `Open_LiftedS8S10_NonIdCrossBoxImpossibility`（因 `ab_in = (-1,-1) ≠ (0,0)`）；同时提纯出真正存活的原子引理 **`Open_LiftedS8S10_NoCaseA_NonIdAb0Beta`**（75 组跑次中 `18/18` 非恒等 `ab_in=(0,0)` `beta` 全部触发 `caseB` 提升，仍无条件推出 6 次 `DetPolyRAM`）。
  3. **`[机证]` `DetQuasiPolyRAM` 指数级放宽（`38C`）**：机证即使允许 $O(\log(n+u+2))$ 次自共享放大（`OpenFrontier_ClosedUTLC_LogBoundedSelfSharing`），仍无条件推出 **`FullUTLC_DetQuasiPolyRAM` 并封死窄门 `L1`**（86 组 6 调度×3 Placement 共 `43,003` 个 `Cat` 中，`895/895` 共享 `ab=(0,0)` 重聚 100% 镜像抵消，`0` 放大）。
  4. **`[实测]` + `[机证]` 激光反例猎手（`38D`）**：对偶化 `B68`、Plotkin CBV/CBN CPS、$\eta$-展开共 `1,530` 次 6 调度×3 Placement 跑次中，`PA1 ∘ PA2` / `StCAS_piece ≥ 2` 仍 **`0 / 828` 破口**，并证明对偶与 CPS 均严格保持 `fnDepth < argDepth`（`innerBeforeOuter`）。

---

## 二、Boss 2（`AltB68B0101_S1(m)` 指数砸至 `~1.0` & 猜想 A）0/1 战况

- **是否把 `AltS1` 总 `eval_ops` OLS 从 `~2.0` 砸到 `~1.0`？NO（`[证伪]`）**——但本轮彻底查清了**为什么所有局部分片/柱面树算法都必然止步于此**：
  1. **`38E`（`OneRunAndLoopCancel38`）全面刷爆常数与局部机制纪录（`0/30` 错配）**：
     - **`AltS1(4..12)`**：总 `eval_ops` 从 `OJ31` 的 `138,302` 砸到 **`40,105`**（**`3.45×–4.25×` vs `OJ31`**、**`1.89×–2.40×` vs `DP37`**）；`beta_ops` 达 **`17.5×` 加速**（`OLS = 1.141`，精确 $\Theta(u)$）；`tail_sh_miss` 100% 清零（`[0,0,0,0]`）；
     - **`DoubleConj(1..5)`**：**`5.13×–8.26×`** vs `OJ31`（`0.69 ops/u`！）；`SqAltF0F1(2)` `4.20×`；`Comm4_Sq(1)` `3.81×`；
     - **受控 `sh = 0` 稳定子回路 `L · R` 2D SLP**：把 `DP37` 的 $\Theta(u^{3/2})$（`26,534`）直接砸回**精确线性 `Θ(u)`（`756`，`35.10×` 加速！）**。
     - **唯一残余立方桶的根因证明**：全部前 5 大 `Cat` 缺失桶中已有 4 个压到 $\le \Theta(u)$，**唯一剩下的 $\Theta(m^3) = \Theta(u^{3/2})$ 桶是 `1run_to_giant_exp_slope`（`[22, 180, 557, 1233]`）**——当 $k < t$ 时，查询 `(2, 001^k 0101)` 严格落在 `supp(U_t)` **内部**，产生两两不同且呈指数爆炸的非仿射输出位长（`45, 313, 2381, 17929, ..., 33,314,042`，每步约 `~26×`），**任何局部仿射分片（`PK_O2O`）或纯柱面树（`38F` `PieceTree38`，零启发式 `OLS = 1.910`）都不可能压缩它**！要想在 `AltS1` 上突破 $\Theta(u^{3/2})$，必须跳出“单点求值 + 局部分片表”，转向**全局 DAG 重结合 / 代数消除**！
  2. **`38G`（在线确定性 `MatrixSLP`）**：`11,783` 次确定性精确 `equal` 查询（零 Karp–Rabin）`0` 错配，全 14 项基准在线高度 `1.31–3.11 log₂|D|`、`avgSt = 1.00–1.02`（消融 `CANON_LC` 则指数爆炸至 `1,333`）。
  3. **`38H`（猜想 A 几何半壁）**：无条件机证 `Q_dual = O(n+u)` 与锚点分裂分解，新构造 `ChainedBilatPureF(m)` 证明 `CG-1` 与 `CG-2` 缺一不可，将猜想 A 几何半壁精确压成单一开放引理 **`UTLC-CG2`**。

---

## 三、全部 8 / 8 独立零信任验收表

| 轨道 | Lean `4.24.0` 模块 | 行数 | 公开 | 私有 | 总定理 | 独立编译 | 禁用词 | 核心 verdict |
|---|---|---:|---:|---:|---:|---|---:|---|
| **38A** | `OrientedStCASProof.lean` | 793 | 19 | 0 | 19 | `EXIT=0` (`2.83s`) | 0 | `[机证]` 逐边不可能 + 2-bit `φ` 势能 |
| **38B** | `LiftedNonIdCrossBoxProof.lean` | 1,410 | 39 | 5 | 44 | `EXIT=0` (`2.49s`) | 0 | `[证伪]` 37A 引理（`termMRef`）+ 提纯 `NoCaseA_NonIdAb0` |
| **38C** | `ExpCopyTaxQuasiPolyProof.lean` | 1,553 | 62 | 0 | 62 | `EXIT=0` (`4.14s`) | 0 | `[机证]` $O(\log u)$ 自共享 $\implies$ `DetQuasiPolyRAM` |
| **38D** | `Boss1SurgicalFalsifier.lean` | 497 | 12 | 0 | 12 | `EXIT=0` (`1.19s`) | 0 | `[实测]` 1,530 跑次 `PA1∘PA2` 0 破口 + CPS 障碍 |
| **38E** | `OneRunLoopCancelBreaker.lean` | 474 | 25 | 0 | 25 | `EXIT=0` (`0.80s`) | 0 | `[实测]` 3.45–8.26× 新纪录 + 证伪局部破 `AltS1` |
| **38F** | `PiecewiseTreeSubDAGSharing.lean` | 389 | 20 | 1 | 21 | `EXIT=0` (`0.68s`) | 0 | `[实测]` 零启发式破受控级联 + 印证微阶梯残余 |
| **38G** | `OnlineMatrixSLPBKEngine.lean` | 1,011 | 42 | 0 | 42 | `EXIT=0` (`1.71s`) | 0 | `[实测]` 11,783 次零 KR 精确 `equal` (`avgSt=1.01`) |
| **38H** | `GeometricHalfConjectureAProof.lean` | 1,523 | 60 | 0 | 60 | `EXIT=0` (`1.71s`) | 0 | `[机证]` `Q_dual=O(n+u)` + 缩至 `UTLC-CG2` |
| **合计** | **8 独立 Lean `4.24.0` 模块** | **7,650** | **279** | **6** | **285** | **8 / 8 PASS** | **0** | **累计 `196` 模块 / `727,153` 行 / `24,174` 定理** |
