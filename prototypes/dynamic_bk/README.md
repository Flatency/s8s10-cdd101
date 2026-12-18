# UTLC 可达图的动态判定

本包使用 CDD101 历史 allAPP / nfrc 语义。先读[通用算法与联合费用](Relation/README.md)。上一轮 [AltS1 专用线性算法](https://github.com/Flatency/s8s10-cdd101/blob/8819c376eaf44ad1c452b15768934864f13b64a0/prototypes/alts1_finite_state/Main/README.md) 已单独提交到 [PR 4](https://github.com/Flatency/s8s10-cdd101/pull/4)。本包的新增内容如下。

| 结果 | 要点 |
|---|---|
| [指数高度的短闭项](Relation/Tower.md) | 仅 8m+17 次交互即可迫使逐原子精确输入缓存产生指数多个键。通用有序区间表在指定调度中只用常数段。专用判定位适用任意调度 |
| [活图空间下界](BetaGeneral/README.md) | 10N+4 个活单元保留任意 N² 个后续 β 位。即使提供后续 fan 答案和指定测试的双指数也一样。允许记忆历史时不构成超线性时间下界 |
| [双指数为零的严格下降](BetaGeneral/Strict.lean) | 19 节点闭项 FIFO 的第 32 步。上游 Lean 求值器直接验证 1 映到 3/4，实际可达性另作程序重放 |
| [COMM 的比较方向](Lineage/README.md) | 下一次相遇能读出前次方向。只有带槽的 fan 产生历史和全部规则、β 位不够。按方向驻留三元组的方案有[124 步反例](Falsify/README.md)，见[左自分配律](Hardness/Failure.md) |
| [树对乘法](Relation/Trees.md) | 开销取决于中间两树同时分叉的位置。给出整个 DAG 的摊还恒等式 |
| [双端消去](Dynamic/README.md) | 在比较上下文中无需计算两条逆桥的实际点像即可约掉共同的 +1 |

一般 UTLC 的近线性界仍开放。两种空间和访问下界都不排斥这样的算法。通用算法已经可以在线给出正确结果。其有预算的前两层合计近线性，尚未控制所有可达查询的后备费用。树对算法可独立运行，不限预算的代价在文中单列。

为方便独立复核，Main 和 AltShape 仅包含 PR 4 中本实验用到的六个文件。其余目录均为本轮结果。

## 复核

在 prototypes/dynamic_bk 目录用 Python 3.12，不加 -O。新代码及同包的接线依赖只需标准库。

~~~powershell
python -B verify_general.py
python -B verify_general.py --lean
~~~

第二条另需 elan 和 Lean 4.24.0。要与历史 Sprint 原机及上游形式化文件对照，请将 BK_ROOT 设为含 sprint_16 和 sprint_39 的路径，CDD_REPO 设为 s8s10-cdd101 根路径。使用下列命令。

~~~powershell
python -B verify_general.py --lean --external
~~~

第三条在临时目录生成上游 ProofNoCaseATwoSubcases 的 olean，不改上游。包内不含历史研究树。程序中的精确分数对照、树平衡审核和任意挑选活动对所用的搜索均为验证开销。文中的全称证明以纸笔推导为主，Lean 的前提和覆盖范围在各页分别列明。
