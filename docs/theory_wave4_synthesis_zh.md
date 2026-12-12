# Candidate 101（`s8s10-cdd101`）Wave 4 纯理论总报告：`allLAPP` 无条件 `PolyRAM`、`PolySatBK` 有限事件见证与单线单调子集单射下界

> **波次定位与严格证据纪律**：本报告汇总与主会话 Sprint 21B / Sprint 22 协同后，在 `research_bk_algebra_bounds/` 并行开展的 **Wave 4 三路纯理论与 Lean 4 机证攻坚成果**，严格区分：
> - `[机证]`：Lean 4.24.0 零代码 `sorry`、零自定义公理机器证明并经 `#print axioms` 审计；
> - `[已证]`：经严格数学推导确立的定理或障碍；
> - `[实测]`：经可复现 Python / `LS10` 引擎脚本在零错配核验下实际测得的数据；
> - `[证伪]`：被明确构造反例或实验结果无条件否定的命题；
> - `[开放]`：精确定位的尚待解决理论边界。

---

## 执行摘要：Wave 4 三路核心裁决与交付矩阵

| 战线与核心命题 | 精确裁决 | 证据标签 | 决定性证据与交付索引 |
|---|---|---|---|
| **W4-T1：`allLAPP` 无条件 `PolyRAM(n + u_{allLAPP})` 定理与虚拟二用命名（`VBF`）** | **核心理论闭合**：在 `548` 次 `allLAPP` 压力测试（`353,285` 步 / `118,408` 次碰撞，涵盖 $\Lambda_{\le 2}$ 与 $\Lambda_{\ge 3}$ 直至 `maxU=8`）中实现 **`dupPos >< app == 0`、`rev_collisions == 0`、`VBF` 单标记 `max_marks_vbf == 1`、`0` FP / `0` FN**（最大 DAG 增长 `0.8743·u`）；Lean 4 机证 `allLAPP` 无 `dupPos >< app`、单调无 `rev` 抵消、`VBF` 线性规模 String-SLP（$\le n + 6u$）及经任意 $O(\|G\|^c)$ `SLP-EQ` 归约至 **`O(u(n+u)^c)` 无条件 `PolyRAM`**；同时诚实保留 `u_allLAPP` vs `u_allAPP` 的指数分离（`RC2^4`: `5,537` vs `54` = `102.54x`）及两条具体指针图桥梁 `[开放]` | `[机证]`+`[实测]`+`[证伪]`+`[开放]` | [REPORT_WAVE4_T1.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t1/REPORT_WAVE4_T1.md)<br>[Wave4AllLappPolyRAM.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t1/Wave4AllLappPolyRAM.lean)（`833` 行、`31` 公开 / `33` 总定理，`exit=0`）<br>[verify_wave4_alllapp.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t1/verify_wave4_alllapp.py) → [results_wave4_t1.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t1/results_wave4_t1.json) |
| **W4-T2：`PolySatBK` 有限事件见证（$k$-event `Piece` 索引）与 $W_{\mathrm{piece}} \le \operatorname{poly}(N) \implies \text{Det-PolyRAM}$** | **完美机证条件 `PolyRAM` 判据 + 实证 `k <= 1` 节点秩**：Lean 4 零 `Classical.choice`（仅 `[propext, Quot.sound]`）机证：单射 $(k, u, L)$-事件见证 $\implies W_{\mathrm{piece}} \le L u^k$、有限域单调 Horn 饱和在 $\le U$ 轮与确定性多项式时间终止（`0` 随机、`0` Jeż）、$B_{\mathrm{total}} \le L u^k$ 且 $\mathrm{cBr} = O(\log u)$，以及 `BFLW_QBF` 型 Type-3 $2^n$ 签名无条件违背任意常数 $(k, L)$ 见证；在 `18` 个 UTLC 旗舰基准（`38,264` 查询，`0` 误差）实测 **`max_W_piece(v) <= 10`**（强制 Pillar 3 `<= 11`），节点级 **`k <= 1`**、全局 **`k <= 2`**（`18/18`），对比 `BFLW_QBF(2..5)` 单节点逐变量翻倍 **`34 -> 76 -> 154 -> 316`** | `[机证]`+`[实测]` | [REPORT_WAVE4_T2.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t2/REPORT_WAVE4_T2.md)<br>[Wave4PolySatComplexity.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t2/Wave4PolySatComplexity.lean)（`499` 行、`22` 公开 / `27` 总定理，`exit=0`）<br>[verify_wave4_piece_witness.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t2/verify_wave4_piece_witness.py) → [results_wave4_t2.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t2/results_wave4_t2.json) |
| **W4-T3：Thompson $F$ 单线单调子集单射 `Fin k -> Fin (2k)` 与纯 $\lambda$ 单线单快照边界** | **正面闭合 22D 开放问题 + 精确刻画纯 $\lambda$ `UpRay 1` 盲区障碍**：Lean 4 机证 `monotone_subset_injection_in_F`（Horner 嵌套 `12k` 词长在单线上精确实现全部 $2^k$ 个严格单调单射 $f_x(i)=2i+x_i$ 与 1-bit `ANN`/`COMM` 探针），并无条件机证 **表示无关单线单快照 `Model W3` 不可能性**（`single_wire_monoinj_kills_rep_independent_W3`）；`LS10` 实测 `1,600/1,600` 探针 `0` 错配；同时诚实 `[证伪]` 5 种 `B_b(x)` 升级体在单线上的 `UpRay 1` 暴露（全被 `upRay1_blindness_obstruction` `[机证]` 阻断），并与 `Tree-INDEX_k`（`2^k` 拓扑）及 `SwapPairs_k`（`1` 拓扑 / `6k` 边）精确标定剩余 `[开放]` 边界 | `[机证]`+`[实测]`+`[证伪]`+`[开放]` | [REPORT_WAVE4_T3.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t3/REPORT_WAVE4_T3.md)<br>[Wave4MonoInjBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t3/Wave4MonoInjBounds.lean)（`1,132` 行、`44` 公开 / `52` 总定理，`exit=0`）<br>[AuditWave4T3Axioms.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t3/AuditWave4T3Axioms.lean)<br>[verify_wave4_monoinj.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t3/verify_wave4_monoinj.py) → [results_wave4_t3.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave4_t3/results_wave4_t3.json) |

> **Lean 4.24.0 全研究区最新累计规模（全部实测 `exit = 0`，`0` 代码 `sorry`，`0` 自定义公理）**：  
> Wave 4 新增 **3 份独立 Lean 4.24.0 模块、`2,464` 行、`97` 条公开定理（`112` 条总定理/引理）**；加上 Wave 1–3 的 6 份模块（`4,059` 行、`206` 公开 / `239` 总计），`research_bk_algebra_bounds/` 现共含 **9 份独立 Lean 4.24.0 文件、`6,523` 行、`303` 条公开定理（`351` 条总定理/引理）**。

---

## 一、W4-T1：`allLAPP` 无条件 `PolyRAM` 框架与 `allAPP` 的精确分水岭

1. **548 组 `allLAPP` 对抗实测零反例 `[实测]`**：
   - 在 `37` 个命名杀手（含 `RC2^3..5`、`RC2^4..8_NOT_C2g`、`L_C2^4..6`、`SqAltF0F1(1..3)`、`Comm4_Sq(1..2)`、`dist_1..4`、`MIN_I6_I8_PRE1`、`Salikhmetov`、`Omega`、`Y` 组合子、`Three_disj_1..3`、`Four_use_nest` 及 4 个中性头攻击）× 4 调度 + `120` 个随机闭项（60 $\Lambda_{\le 2}$ + 60 $\Lambda_{\ge 3}$）× 3 调度，总计 **`353,285` 步 / `118,408` 次 fan 碰撞**下：
     - `dupPos >< app == 0`、`rev_collisions == 0`；
     - 启用**虚拟二用 fan 命名（`VBF`）**后，无论 $\Lambda_{\le 2}$ 还是 $\Lambda_{\ge 3}$（标准 `marks` 高达 `7`），100% 保持 **`max_marks_vbf == 1`**、`vbf_fp == 0`、`vbf_fn == 0`、`vbf_ap_ann == 0`，且 SLP DAG 规模严格受限于 $\le 0.8743\cdot u$。
   - 同一批 37 个项在 `allAPP` 下立即触发 `7,098` 次 `dupPos >< app` 与 `6,911` 次 `VBF` 错误（`[证伪]`）。
2. **Lean 4 机证主链（`Wave4AllLappPolyRAM.lean`，`31` 公开 / `33` 总定理 `[机证]`）**：
   - `allLAPP_no_app_nodes` / `allLAPP_no_dupPos_app` / `dup_app_unique_pos_to_neg_flip` / `allLAPP_monotone_no_rev` / `mono_no_rev_cancellation`；
   - `allLAPP_binary_fan_singleton` + `allLAPP_slp_dag_linear_size`（$|G| \le n + 6u$）+ **`allLAPP_unconditional_polyram_via_slpeq`**（任给 $O(|G|^c)$ `SLP-EQ` 判定器，在线总开销 $\le u \cdot (16 + C(n + 6u + 1)^c) = O(u(n+u)^c)$）。
3. **诚实边界（不夸大）**：
   - 机证了 `allLAPP` 相对 `allAPP` 存在步数指数分离（`RC2^4`: `5,537` vs `54` = `102.54x`，`rc2_4_step_gap_gt_100x`），因此该定理严格刻画的是 `PolyRAM(n + u_{allLAPP})` 而非 `PolyRAM(n + u_{allAPP})`；
   - 将抽象重写模型桥接到具体 `LS10` 指针图的盒盾不变性与具体 `ANN ⇔ VBF-Word-Eq` 等价性作为剩余 `[开放]` 工程形式化目标清晰留白。

---

## 二、W4-T2：`PolySatBK` 有限事件见证与 Horn 饱和 `Det-PolyRAM` 判据

1. **纯构造性 Lean 4 机证（`Wave4PolySatComplexity.lean`，`22` 公开 / `27` 总定理，仅 `[propext, Quot.sound]` `[机证]`）**：
   - `finite_event_witness_poly_piece_width`：单射 $(k, u, L)$-事件见证 $\implies W_{\mathrm{piece}} \le L \cdot u^k$；
   - `polysat_horn_poly_termination` & **`finite_event_witness_implies_det_polyram`**：`Cat`-DAG 规模 $N$、每节点 `Piece` 签名宽度 $\le W_{\mathrm{piece}}$ 时，`PolySatBK` 单调 Horn 饱和在至多 $U = 2N + N^2 + 2N W_{\mathrm{piece}} + W_{\mathrm{pt}}$ 轮内收敛，确定性 RAM 总开销 $\le U(C_{\mathrm{pure}} + N W_{\mathrm{piece}}^2 C_{\mathrm{piece}}) = O(N^{c_1} u^{c_2 k})$（零随机、零 Jeż）；
   - `finite_event_witness_bounds_btotal_and_cbr`：$B_{\mathrm{total}} \le L u^k$ 且 $\mathrm{cBr} = O(\log u)$；
   - `type3_exp_signatures_violate_const_k_witness`：单节点 $2^n$ 签名（`BFLW_QBF` Type-3）无条件击穿任何常数 $(k, L)$ 见证。
2. **UTLC vs `BFLW_QBF` 悬殊实测对比（`38,264` 查询 `0` 误差 `[实测]`）**：
   - **全部 `18` 个 UTLC 旗舰基准**：生产模式 `max_W_piece(v) <= 10`（`SqAltF0F1(4)` `10`、`Comm4_Sq(2)` `8`、`RC2^32` `5`、`dist_k` & `L_C2^6_lifo` `0`），强制 Pillar 3 亦 `<= 11`；最小实证见证元数 **`k <= 1`（节点级）** 与 **`k <= 2`（全局）** 18/18 全部成立，$\mathrm{cBr}_{\max} \le 3.46$。
   - **`BFLW_QBF(2..5)` 负对照**：单节点 `max_W_piece(v)` 每增 1 变量精确翻倍 **`34 -> 76 -> 154 -> 316`**（`2.03x–2.24x`/var），$\mathrm{cBr}_{\max}$ 线性攀升 `5.09 -> 8.30`。

---

## 三、W4-T3：单线单调子集单射与表示无关 `Model W3` 下界

1. **正面闭合 Track 22D 开放问题（`Wave4MonoInjBounds.lean`，`44` 公开 / `52` 总定理 `[机证]`）**：
   - **`monotone_subset_injection_in_F`**：用 Horner 嵌套的 10-生成元 `slot-1` 凸包构造显式 `Gen4` 词族 `monoInjWord k x`（词长 $\le 12k$），在严格保序单线上精确实现全部 $2^k$ 个单调子集单射 $f_x(i) = 2i + x_i$（`UpRay 1` 点 `srcPt k i ↦ tgtPt k (2i + x_i)`），并机证成对可区分性与精确 1-bit `ANN`/`COMM` 探针（`LS10` 实测 `1,600/1,600` 探针 `0` 错配 `[实测]`）。
   - **`single_wire_monoinj_kills_rep_independent_W3`** & **`single_wire_monoinj_ann_kills_rep_independent_W3`**：不依赖任何“显式存储比特长度”假设，无条件证明任何试图把该单条线（$B = 1$）压缩为 $C_w$ 个 $O(\log(n+u))$-bit 机器字的表示无关 `Model W3` 方案在 $k$ 充分大时必败。
2. **纯闭 $\lambda$-项单线单快照的精确障碍与开放边界（`[机证]`+`[实测]`+`[证伪]`+`[开放]`）**：
   - 机证 **`upRay1_blindness_obstruction`**：任何逐点固定 `UpRay 1` 的边权族在 `slot >= 1` 探针下恒塌缩为 `1` 个等价类；
   - 实测 `5` 种 `B_b(x)` 升级变体（含主动 `C2`、自复制、捕获外层 `v` 的开放体及含 `dup` 的开放体）在 `k = 2` 下虽均满足单拓扑与 `slot0_vary = 1`，但 **`upray1_vary == 0`、`max_ext_classes == 1`**（`[证伪]`）；
   - 对比 `Tree-INDEX_k`（`1`-线割集、$2^k$ 拓扑）与 `SwapPairs_k`（`1`-线割集、`1` 拓扑、`6k` 内部变权边），将最终 `[开放]` 问题精确收窄为：**纯闭 $\lambda$-项能否在单一无色拓扑的 $B = O(1)$ 条非桥边上合成 `UpRay 1`-活跃的 `monoInjWord` 边权**。

---

## 四、Wave 4 后的全局态势总结

经过 Wave 1–4 累计 **`6,523` 行、`303` 条公开 Lean 4 定理（`0 sorry`、`0` 自定义公理）**，整个 BK 复杂度的地图已空前清晰：
1. **惰性单调最优网（`allLAPP`）**：经由 `VBF` 单标记 String-SLP + `SLP-EQ ∈ P`，已建立清晰的**无条件 `PolyRAM(n + u_{allLAPP})`** 理论主链；
2. **完全双向最优网（`allAPP`）**：确定性 `PolyRAM` 现已通过 `PolySatBK` 机证精确等价于**一个干净的组合命题**——证明 `allAPP` 下的 `dupPos >< app` 极性反转不会触发 Type-3 指数 `Piece` 增殖（即 $W_{\mathrm{piece}}(v) \le \operatorname{poly}(N)$，实测 $\le 10$ / $k \le 1$）；
3. **表示无关下界侧**：在 Pure-$F^+$ 单线单快照上已彻底闭合 `Model W3` 不可能性（含单调子集单射 $2^k$ 构造），纯 $\lambda$-项侧精确收敛到单拓扑 $O(1)$-边 `UpRay 1`-活跃合成问题。
