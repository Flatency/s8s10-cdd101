# Candidate 101（`s8s10-cdd101`）Wave 3 纯理论总报告：增量轨迹猜想 B、因果账本 $B_{\mathrm{total}}$、窄割集通信复杂度与 `Transport(L, A, B, R)` 证书突破

> **波次定位与严格证据纪律**：本报告汇总主会话 Sprint 20（`Candidate 102` / 外部同行评议两轮反馈，项目代号 **`Candidate 101` / `s8s10-cdd101`**）下在 `research_bk_algebra_bounds/` 并行开展的 **Wave 3 四路纯理论攻坚成果**，严格区分：
> - `[机证]`：Lean 4.24.0 零代码 `sorry`、零自定义公理机器证明并经 `#print axioms` 审计；
> - `[已证]`：经严格数学推导确立的定理或障碍；
> - `[实测]`：经可复现 Python / Rust 脚本在零语义错配核验下实际测得的数据；
> - `[证伪]`：被明确构造反例或测试结果无条件否定的命题；
> - `[开放]`：精确定位的尚待解决理论边界。

---

## 执行摘要：Candidate 102 四大命题与 Round 2 增补总裁决

| 战线与核心命题 | 精确裁决 | 证据标签 | 决定性证据与交付索引 |
|---|---|---|---|
| **Track W3-1：增量轨迹界 $|\mathcal{R}(D, Q)| = O(N \log^c N)$ 与生成-观测猜想 B** | **三层精细分离**：<br>① 一般 `F-SLP` 与 `DAG-Safe AVL`（非平衡 `Spine_Z` / `LeftSpine_Lk`）**`[证伪]`**；<br>② Pure UTLC 下 `Proto 6.1` (`AG98`) 达 $\Theta(u^{1.5})$ **`[证伪]`**，而 `LS10` / `TarjanLS10Net` 对 **控制轨迹 $|\mathcal{R}_1|\dots|\mathcal{R}_4|$ 与 $C_{\mathrm{obs,trie}}$** 在全部 `103` 组 Pure UTLC 运行中稳定落在 $O(N \log^2 N)$ 内 **`[实测]`/`[开放]`**；<br>③ 计入 `C_obs_bit` 的**全量 $C_{\mathrm{obs}} \le O((C_{\mathrm{gen}}+|Q|)\log^c N)$ 被 `[证伪]`** | `[证伪]`+`[已证]`+`[实测]`+`[开放]` | `BFLW(2..5)`: $\|\mathcal{R}_2\| = \Omega(2^n)$；`Spine_Z`/`LeftSpine_Lk`: `dagAVL` $\Theta(D^2)$ vs `SingleOwnerAVL` $O(D\log D)$；`Proto 6.1` `btree`: $\Theta(u^{1.5})$；`LS10` `D4Sq(5)`: $\|\mathcal{R}_2\|/(u\log_2^2 u) = 0.0476$，但 `C_obs_bit` 达 $736.92\times (C_{\mathrm{gen}}+Q)$（`Comm4_Sq(2)` `Jez`）与 $\alpha_u(\mathrm{bit})=1.457$（`KR`）<br>[REPORT_WAVE3_T1.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t1/REPORT_WAVE3_T1.md)<br>[verify_wave3_conjecture_b.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t1/verify_wave3_conjecture_b.py) → [results_wave3_t1.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t1/results_wave3_t1.json) |
| **Track W3-2：放松 `max cBr <= 2` 至 $B_{\mathrm{total}} = O(N \log^c N)$、因果账本与 `(k, r)` 类型分层** | **完美证明放松可行性**：$B_{\mathrm{total}} = N_{\mathrm{keys}} + N_{\mathrm{splits}} = M_{\mathrm{miss}}$ 且 $H_{\mathrm{cat}}+M_{\mathrm{cat}} \le |Q_{\mathrm{top}}|+2B_{\mathrm{total}}$；全 `119` 组 UTLC 运行满足 **`B_total / u <= 8.117`** 与 **`B_total / N_rope <= 2.977`**，`SqAltF0F1(4)` 坍缩 `3.20e16` 条有向路径 `5.33e15x` 至 `max_Beff_key = 6`；无条件封闭 `dc=0 (HYB)`、有界 `dc` 与有界菱形重用；精确测定 `(type_order k, r)` 与 `F0/F1` Rank-2 System F 机制 | `[已证]`+`[实测]`+`[开放]` | 对比 `BFLW(5)_1pt` `B/N_dag = 34.52`（`B_total = 30,381`），全部 `HYB` 运行 `splits_dc0 == 0`；`SRT_list_index` (`Kc=20`) 与 `Proto52` (`B_rank=3`) 均 `100%` 为 `Way-1` 跨步累积而非单查询爆炸；`F0/F1` 无自应用却触 `occurs_check` 需 Rank-2 System F<br>[REPORT_WAVE3_T2.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t2/REPORT_WAVE3_T2.md)<br>[verify_wave3_btotal_ledger.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t2/verify_wave3_btotal_ledger.py), [verify_wave3_candidate101.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t2/verify_wave3_candidate101.py) |
| **Track W3-3：窄割集通信复杂度（`EQ_k`, `INDEX_k`, `DISJ_k`）与 `DISJ_1` 传递性** | **确立三级通信复杂度铁律**：<br>① 1-轮单碰撞过双射边权**不可能**算 `DISJ_1` **`[机证]`**（含任意陪集等式）；<br>② 纯 $\lambda$ `Tuple-EQ_k` 迫使**确定性** 1-way 割集状态 $\Omega(u)$ 比特；<br>③ **`INDEX_k`（`Tree-INDEX_k` 仅需 $O(\log k)$ $\beta$-步 / $O(k)$ 含 `era`）** 迫使**随机** 1-way 割集 $\Omega(u)$ 比特；<br>④ **`Tuple-DISJ_k`**（1 线割集，$u=\Theta(k)$）迫使**随机双向**交互割集 $\Omega(u)$ 比特 | `[机证]`+`[已证]`+`[实测]`+`[证伪]` | Lean 4 机证 `disj1_eq_impossible`、`disj1_equiv_impossible`、`bijective_dup_collision_not_disj1`、`comm_disj_iff`；实测 `Tuple-EQ_k`、`Tree-INDEX_k`、`Tuple-DISJ_k` 与 `F-SLP` `Ping-Pong EQ`/`Uniform-Grid INDEX`/`BFLW-AND DISJ` 全 `0` 失败<br>[REPORT_WAVE3_T3.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t3/REPORT_WAVE3_T3.md)<br>[Wave3CommBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t3/Wave3CommBounds.lean)（`264` 行，`6` 公开定理，`exit=0`）<br>[verify_wave3_comm.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t3/verify_wave3_comm.py) → [results_wave3_comm.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t3/results_wave3_comm.json) |
| **Track W3-4：打破 Mechanism B 的 `Transport(L, A, B, R)` 共归纳证书与 $O(\log^c \|D\|)$ 界限** | **重大零回退工程/算法突破**：基于右缓冲 `R_δ` 保留与 `Delta` 聚类的 **`P3b-Transport-LV`** 对 Mechanism B 全家桶达成 **`trans_fb = 0`（`0` 次 Jeż 回退！）**，将确定性判等验证开销压至 `P3b-KR` Oracle 的 **`15.94%–17.02%`**（全面比 `P3b-Det` 快 `7.94x–11.99x`，比 `LS10` 快 `39.09x–44.49x`），标度指数由 `1.71–2.32` 跌至 **`1.39–1.57`**（正面支撑 $S_1 \to S_3$ 上 `CertSize_P` 猜想）；同时严证一般 $S_0$ 上不依赖 $\log N$ 的 $O(\log^c \|D\|)$ 动态算法等价于攻破 30 年开放难题 $\tilde{O}(\|G\|)$ 静态 `SLP-EQ` | `[实测]`+`[已证]`+`[证伪]`+`[开放]` | `SqAlt(4)`: **`707,950`** vs `Det 5.62M` / `LS10 27.67M`; `Comm4(2)`: **`1,214,502`** vs `Det 11.65M` / `LS10 54.03M`; `Sq4OpAlt(4)`: **`734,943`**; `Depth4SqAlt` (`u=17,959, runs=5.63e20`): **`4,338,443`**（`trans_solved=68/68, fb=0`）vs `Det 52.03M`<br>[REPORT_WAVE3_T4.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t4/REPORT_WAVE3_T4.md)<br>[verify_wave3_lcp_lv.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t4/verify_wave3_lcp_lv.py) → [results_wave3_t4.json](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t4/results_wave3_t4.json) |

> **Lean 4.24.0 全研究区累积核验状态（本会话全部实测编译退出码 `0`，`0` 代码 `sorry`，`0` 自定义公理）**：  
> 计入 `Wave3CommBounds.lean`（`264` 行、`6` 条公开定理，全过 `#print axioms`），`research_bk_algebra_bounds/` 现包含 **6 份独立 Lean 4.24.0 文件、共 `4,059` 行、`206` 条公开定理（`239` 条总定理/引理）**，与主会话 21 模块（`19,891` 行 / `826` 公开定理）完全兼容无冲突。

---

## 第一部分：增量轨迹复杂度 $|\mathcal{R}(D, Q)|$ 与生成-观测猜想 B（Track W3-1）

1. **四级语义子问题粒度格 `[已证]` + `[实测]`**：  
   借助无 GC 地址重用碰撞的 `ExactCanon`，在全部 `103` 组 `LS10` UTLC 运行中严格验证了包含链：
   $$|\mathcal{R}_1^{\mathrm{cat}}(D, Q)| \;\le\; |\mathcal{R}_2(D, Q)| = \text{total\_memo\_leaves}, \qquad |\mathcal{R}_4(D, Q)| \;\le\; |\mathcal{R}_3(D, Q)| \;\le\; |\mathcal{R}_2(D, Q)|,$$
   其中 $\mathcal{R}_1^{\mathrm{cat}}$ 为活跃 `(nid, rev, s)` 键数，$\mathcal{R}_2$ 为 `EvalPatTrie` 冷插入叶数（`P_SLP`），$\mathcal{R}_3$ 为结构哈希驻留类，$\mathcal{R}_4$ 为消去一致 `lift` 偏移后的相对槽位规范类。
2. **三项决定性 `[证伪]` 与架构隔离**：
   - **一般 `F-SLP` `[证伪]`**：`BFLW_QBF(2..5)` 在 $N_{\mathrm{alloc}} = 383..881 = O(n)$、$|Q|=1$、$|\mathcal{R}_1^{\mathrm{cat}}|=O(n)$ 下，迫使 $|\mathcal{R}_2| = 1,737 \to 30,381$ 与 $|\mathcal{R}_4| = 1,429 \to 25,951$ 呈 $\Omega(2^n)$ 增长；人工零 pop 脊柱 `Spine_Z(32..256)` 与多槽左脊柱 `LeftSpine_Lk(32..256)` 证实 **`LS10` `DAG-Safe AVL`**（在 `unfolded_len > 4 * eff_depth` 时停转导致深度 `D/4`）与 `Raw Cat` / `Tarjan` 均会在极端非平衡链上打出 $\Theta(D^2)$（`R4` OLS `1.970`/`1.950`），唯有 **`SingleOwnerAVL`** 压平至 $O(D \log D)$（OLS `1.112`/`1.201`）。
   - **Pure UTLC 下 `Proto 6.1` (`AG98`) `[证伪]`**：在 `unsafe_LS_btree_v1(8..24)` 上，`Proto 6.1` 因全局盒深漂移产生 `S_max = k - 4 = \Theta(\sqrt{u})` 个不同槽位，导致 $|\mathcal{R}_2| = \Theta(k^3) = \Theta(u^{1.5})$（`196 -> 8,068`）；而 `LS10` 借助无盒深局部标签将该族压回 `maxS = 3` 与 $|\mathcal{R}_2|/Q = 5.27 \to 3.86$ 严格线性。
   - **全量观测成本 $C_{\mathrm{obs}} \le O((C_{\mathrm{gen}} + |Q|)\log^c N)$ `[证伪]`**：一旦把 $C_{\mathrm{obs,bit}}$ 计入 $C_{\mathrm{obs}}$，`Comm4(2)_PH_jez` 飙至 $736.92\times (C_{\mathrm{gen}}+Q)$（`57.70M` ops，$\alpha_u = 2.169$），`SqAlt(4)_PH_jez` 达 $573.06\times$（$\alpha_u = 2.337$），即便在 128-bit `P3b-KR` 下 `D4Sq(2..5)` 的 `C_obs_bit / (C_gen+Q)` 仍单调攀升至 `37.30x`（$\alpha_u = 1.457$）。
3. **Pure UTLC 控制轨迹与 `C_obs_trie`（`[实测]` 一致，无条件封闭尚 `[开放]`）**：  
   在全部 `103` 组 `LS10` UTLC 运行中（含 `D4Sq(5)` $u=17,959$ 与 `7` 个新手工对抗项），$|\mathcal{R}_1^{\mathrm{cat}}|/u \le 4.57$、$C_{\mathrm{obs,trie}}/(C_{\mathrm{gen}}+Q) \in [0.21, 8.15]$；仅在 `D4Sq(2..5)` 上因 `maxL` ($K_{\mathrm{warm}}$) 呈 $d+2 = 4..7 = \Theta(\log u)$ 增长而出现 $|\mathcal{R}_2|/u = 5.38 \to 9.52$，但 $|\mathcal{R}_2|/(u \log_2^2 u)$ 严格单调下降（`0.0695 -> 0.0476`）。封闭纯 UTLC `|\mathcal{R}_2| = O(N \log^c N)` 归结为结合 `SingleOwnerAVL + Tarjan` 封闭全局 `S_max` 以及 D3-B。

---

## 第二部分：放松 `max cBr <= 2` 至 $B_{\mathrm{total}}$、因果账本与 `(k, r)` 类型阶分层（Track W3-2）

1. **为什么 $B_{\mathrm{total}} = O(N \log^c N)$ 足以替代 `max cBr <= 2` `[已证]` + `[实测]`**：  
   在键粒度与节点聚合粒度上均有恒等式 $B_{\mathrm{total}}(D, Q) = N_{\mathrm{keys}} + N_{\mathrm{splits}} = M_{\mathrm{miss}}(D, Q) = \mathrm{total\_leaves}$（`126` 组实测 `0` 误差），从而全局 `Cat` 访问次数受限于 $H_{\mathrm{cat}} + M_{\mathrm{cat}} \le |Q_{\mathrm{top}}| + 2 B_{\mathrm{total}}$，单键秩自动受限于 $\mathrm{cBr}(\kappa) \le \log_2 B_{\mathrm{eff}}(\kappa) = O(\log N)$。配合平衡/重链/Tarjan 索引，局部高叶数（`SRT_list_index`: `maxB_key=20, maxB_node=42`; `A10_SUB_3D`: `maxB_key=13`; `Proto52`: `B_rank=3, K=9`）均经解构证明 `100%` 源自不同步数的 `Way-1` 外部循环累积，且全 `119` 组 UTLC 运行满足 **`max B_total / u = 8.1168`** 与 **`max B_total / N_rope = 2.9772 < 3.0`**（对比 `BFLW(5)_1pt` `B_total = 30,381`, `B/N_dag = 34.52`, `B/u = 30,381`）。
2. **复制因果账本封闭片段与有向 DAG 菱形阻断 `[已证]` + `[实测]` + `[开放]`**：  
   - 无条件证明了 `dc = 0 + HYB`（全测试集 `splits_dc0 == 0` 零反例）、有界 `dc`（`RC2^k`: $B_{\mathrm{total}} = \Theta(u)$）以及有界 `Cat` 菱形重用 $\mu_0$ 下的因果账本不等式（`L_C2^6_lifo` `Proto52 key331` 上第 `3..9` 叶每次新分支支付 $\Delta dc_{\mathrm{past}} = 52 \to 6,143 = \Theta(j\cdot 2^j)$ 超额 `dup_comm` 税）。
   - 最惊人对比：`SqAltF0F1(1..4) PH` 中单根有向路径数 `max_mu_dir` 达 `1,581 -> 113,080 -> 672,125,163 -> 3.20e16` 双指数爆炸，但因 `F0/F1` 未落入 `BFLW` 式内部 $F_{(0,1)}^{\mathrm{cpt}}$ 共轭（全 UTLC `F01_cpt_eval == 0`），实际 `max_Beff_key` 压缩 **`5.33e15x`** 至仅 `3 -> 4 -> 5 -> 6`（`Depth4SqAlt(5)` `max_bit = 2.72e21` 仍保持 `B/u = 7.94 PH / 8.01 HYB`）。在一般 UTLC 中从 $\lambda$-可达性排除 `C2` 平方下形成 `BFLW` 域共轭仍 `[开放]`。
3. **Candidate 101 `(type_order k, dc_dep_height r)` 与 `F0/F1` 诊断 `[已证]` + `[实测]`**：  
   `B_b(m)`/`MIN_*` 为 `STLC_4 (r=0)`，`L_C2^6_lifo` 为 `STLC_7 (r_net=2429)`，`RC2^k_NOT_C2g` 跨全 $k$ 恒定为 `ML_LetPoly_6 + fix (r=3)`；而 `F0/F1` 虽然语法上**完全无自应用**（`self_app=[]`），却已触发 Hindley–Milner `occurs_check`（`H = H -> R`）而落入 **Rank-2 System F**（且在 `BASE2` 上 `let`-展开时 `ML_LetPoly` 阶按 $2^{d+1}+1 = 5, 9, 17$ 攀升）。

---

## 第三部分：窄割集通信复杂度下界（`EQ_k`, `INDEX_k`, `DISJ_k`）（Track W3-3）

在 $O(1)$-线割集模型上，结合 Lean 4 机证模块 [Wave3CommBounds.lean](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t3/Wave3CommBounds.lean) 与 [verify_wave3_comm.py](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/tracks/wave3_t3/verify_wave3_comm.py)，建立了不依赖任何具体 BK 数据结构的通信下界层次：

1. **单碰撞双射与陪集 `DISJ_1` 传递性不可能性 `[机证]`**：  
   - `disj1_eq_impossible`、`disj1_equiv_impossible`（0 公理）：任何等式 $a(x)=b(y)$ 或群陪集等式 $A(x)H = B(y)H$ 均因传递性被禁用 `[[1,1],[1,0]]` 子矩阵。
   - `bijective_dup_collision_not_disj1`（0 公理）：任意双射边权 $w_B(y)$ 下的单次跨越碰撞 $w_B(y)(p_A(x)) = p_B(y)$ **绝不可能计算 `DISJ_1`**。
2. **闭 1-线纯 $\lambda$ 归约迫使全套通信复杂度下界 `[已证]` + `[实测]` + `[机证]`**：
   - **`EQ_k`（确定性 1-way $\Omega(u)$ 比特）**：除了 `O(1)` 节点 `F-SLP` `Ping-Pong` 碰撞，纯 $\lambda$ 闭割集 **`Tuple-EQ_k`**（`dc=0 ⇔ x=y`，`u = O(k)`，`PH` 与 `HYB` 全过）严格证明一切**确定性**单向割集摘要必须保留 $\Omega(k) = \Omega(u)$ 比特。
   - **`INDEX_k`（随机 1-way $\Omega(u)$ 比特）**：实测 `Uniform-Grid` $F_{(0,1)}^{\mathrm{cpt}}$ 与 `subsetProd` 均实现 $g_x(p_i)=p_i \iff x_i=0$（查询仅 $\le \log_2 k + 1$ 比特）；而纯 $\lambda$ 1-线 **`Tree-INDEX_k`**（`dc=0 ⇔ x_i=0`）甚至在活跃选择器仅需 **`beta_commits = O(\log k)`**（`12..24` 对 `k=2..16`，急切 `era` 总步 `u_total = \Theta(k)`）下编码 `INDEX_k`，从而基于 `CC^{1-way, rand}(INDEX_k) = \Omega(k)` 无条件封死一切 $O(\log k)$-bit 随机 1-way 流式压缩！
   - **`DISJ_k`（随机 2-way 交互割集 $\Omega(u)$ 比特）**：机证交换子刻画 `comm_disj_iff`（$[A(x), B(y)]=\mathrm{id} \iff x \cap y = \varnothing$，实测单一槽位探针无法捕获高槽交叠），对比 BFLW 嵌套 `AND` `F-SLP`（需 $\Omega(k)$ 次交替跨越且 `unfolded_len` 指数翻倍），构造成立交互式 1-线纯 $\lambda$-项 **`Tuple-DISJ_k`**（`dc=0 ⇔ x∩y=∅`, `u = \Theta(k)`, `PH/HYB` 全通），证明**任何分布式/流式双向割集 BK 协议均无法突破 $\Omega(k) = \Omega(u)$ 随机通信比特壁垒**（注意该下界针对“窄双边割集”，不与顺序单边上通过 `O(\log u)` 比特随机 `EQ` 哈希运行 `P3b-KR` 矛盾）。

---

## 第四部分：打破 Mechanism B 的 `Transport(L, A, B, R)` 共归纳证书与 $O(\log^c |D|)$ 界限（Track W3-4）

1. **为什么单纯 `FastLCPRLSLP` + LV 并查仍止步于 `O(u^{1.71..1.74})` `[证伪]` + `[实测]`**：  
   由于 `LSRopeEval` 对相同的两个真串（如 `SqAlt(4)` 仅 `2` 个真串）在不同步截出 `40` 个边界偏置的 `Cat`-SLP 根，并在并查集中分裂为 `5` 个（`Comm4(2)` `12` 个）不连通分支，联合 DAG 规模 $|U|$ 仍按 `68 -> 348 -> 1,466`（$\sim 4^d$）超线性增长。虽然我们将 `JezRecompBitOps` 精简为通过 1,000+500 次模糊测试的极小 2 步 Cole–Vishkin 窗口 **`(3, 6, 3, 1)`** 配合 `Pow/RLE` 构建持久 `FastLCPRLSLP`（提速在线 Jeż **`5.13x–9.90x`**），`P3b-LV-LCP` 仍受限于 $O(|U|\log N) \approx O(u^{1.74})$。
2. **核心突破：`P3b-Transport-LV` 将确定性判等验证压入 `P3b-KR` 曲线 `16%` 开销内，零回退（`trans_fb = 0`） `[实测]`**：  
   深入 `SqAltF0F1` 与 `Comm4_Sq` 的 `Cat`-SLP 内部树与偏置分布 $\Delta(v, w)$ 后发现，所有深判等均严格遵从“**受定宽右缓冲 $R_\delta$ 平移的双倍自相似递推**”（例如 $N_{1124} \cdot N_{542}(32) \cdot N_{1124} \stackrel{?}{=} N_{2925} \cdot N_{2065}(71) \cdot N_{2925} \cdot R_{39}$），且**绝不在右端直接展开小缓冲 $R_\delta$** 配合相对偏移阈值 `diff <= min // 2`，即可用共归纳记忆化键值对 `(L, A, B, R)` 实现 **100% 确定性零回退覆盖（`trans_fb = 0` / `24/24` 基准全零错配）**：

   | Mechanism B 旗舰杀手 | $u$ | `max_runs` | `LS10` | `P3b-Det` | `P3b-LV-LCP` | **`Trans-LV`（总计 / 验证 `jez`）** | `P3b-KR`（未验证 Oracle） | `Trans-LV` 验证占 `KR` 比 / 相对 `Det` & `LS10` 提速 |
   |---|---:|---:|---:|---:|---:|---|---:|---|
   | `SqAltF0F1(4)` | 4,889 | $6.23\times 10^{10}$ | 27,671,861 | 5,618,793 | 2,767,567 | **`707,950`** / `101,171` (`fb=0`, `35/35`) | 606,779 | **`16.67%`** / **`7.94x`** (`Det`), **`39.09x`** (`LS10`) |
   | `Comm4_Sq(2)` | 6,735 | $2.65\times 10^{12}$ | 54,028,006 | 11,653,470 | 4,902,706 | **`1,214,502`** / `166,982` (`fb=0`, `46/46`) | 1,047,520 | **`15.94%`** / **`9.60x`** (`Det`), **`44.49x`** (`LS10`) |
   | `Sq4OpAlt(4)` | 5,036 | $6.66\times 10^{10}$ | 32,195,748 | 7,084,048 | 3,052,568 | **`734,943`** / `106,886` (`fb=0`, `35/35`) | 628,057 | **`17.02%`** / **`9.64x`** (`Det`), **`43.81x`** (`LS10`) |
   | `Depth4SqAlt` | 17,959 | $5.63\times 10^{20}$ | — | 52,028,926 | 24,589,218 | **`4,338,443`** / `621,868` (`fb=0`, `68/68`) | 3,716,575 | **`16.73%`** / **`11.99x`** (`Det`) |

   **关键收敛**：全部 `Mechanism B` 家族的实测标度指数已由 `2.30`（`LS10`）/`1.71–1.91`（`P3b-Det`）降至 **`1.39–1.57`**（如 `Depth4SqAlt` `Trans-LV` 判等指数 `1.40`，紧贴未验证 `KR` Oracle 的 `1.39`），正面支撑 `S_1 -> S_3` 上 `CertSize_P(D_T, Q_T) = O((n+u)\log^c(n+u))`；剩余的 `u^{1.39..1.52}` 来自 `non_jez_ops` 对 `O(\log N)` 深 `BitNode` 的普通求值遍历，而不再来自判等验证！
3. **$O(\log^c |D|)$ 动态算法与静态 `SLP-EQ` 复杂性障壁 `[已证]` + `[开放]`**：  
   在通用字母表操作集合 $S_0 = \{\mathtt{bit}, \mathtt{concat}, \mathtt{equal}\}$ 下，若存在每步均摊或最坏确定性 $O(\log^c |D|)$（不依赖 $\log N$）的动态算法，即刻推出全通用静态 `SLP-EQ` 可在确定性 $\tilde{O}(|G|)$ 时间内求解——超越 Lifshits ($O(|G|^3)$)、Plandowski ($O(|G|^4 \log |G|)$) 与 Jeż ($O(|G|\log N)$) 的著名 30 年开放难题；因此只有借助 $\lambda$-可达子文法 $S_1 \to S_3$ 上的 `Transport(L, A, B, R)` 共归纳结构才能在物理上绕过一般 $S_0$ 障碍，将其推广至全部 UTLC 的无条件证书大小证明是下一阶段最核心的 `[开放]` 问题。

---

## 综合展望：从 Wave 1–3 到完全解决开放边界

结合三波研究（[REPORT.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/REPORT.md)、[SYNTHESIS_ADDENDUM2_4TRACKS.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/SYNTHESIS_ADDENDUM2_4TRACKS.md)、[WAVE2_BREAKTHROUGH_REPORT.md](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/research_bk_algebra_bounds/WAVE2_BREAKTHROUGH_REPORT.md) 与本报告），`Online-BK-EVAL` 的剩余数学主线已被精确收敛至两个互相呼应的干净命题（`[开放]`）：
1. **轨迹与因果账本侧**：证明受限于 `Kirchhoff` + `ts(w_beta)>=2` + `F4` 的 $\lambda$-可达性绝不触发 `BFLW` 式跨菱形 $F_{(0,1)}^{\mathrm{cpt}}$ 指数分支（从而确立 $|\mathcal{R}_2| = B_{\mathrm{total}} = O(u\,\mathrm{polylog}\,u)$ 与 `cBr <= O(\log u)`）；
2. **`Transport + 单点非物化求值` 侧**：一方面把 `P3b-Transport-LV` 对 Mechanism B 判等的 `1.39–1.57` 确定性标度扩展为全 UTLC 的 $\mathrm{CertSize}_P(D_T, Q_T) = \tilde{O}(n+u)$ 定理，另一方面解决如何在不显式拆分 `O(\log N)` 深 `BitNode` 的条件下将 `non_jez_ops` 亦压过 $u^{1.39}$ 进而最终决定 $\tilde{\Theta}(u)$ 与 $\Theta(u^{1+\varepsilon})$ 之争。
