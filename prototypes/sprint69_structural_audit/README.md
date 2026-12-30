# 两个可独立复核的观察（v4.37，2fc1dca）

## 68B6 的复杂度谓词

[NBvsBFPSPACEDichotomy.lean 第 6605–6629 行](../../formalization/lean4/lean_pkg/NBvsBFPSPACEDichotomy.lean#L6605-L6629) 给出函数、耗时函数以及各自的约束。当前结构没有要求耗时由该函数的运行产生。

[CheckTime.lean](CheckTime.lean) 导入原模块，检验三件事。

* 令 `decideQBF := evalQBF`，`time := fun _ => 0`。正确性由 `rfl` 得到，时间上界由 `Nat.zero_le` 得到。于是该文件定义的 `TQBF_in_P` 无条件成立。
* 所以 `theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM` 的前提 `¬ TQBF_in_P` 在此定义下不可满足。
* 反过来，`nb_forgets_cost` 给出精确等价式。现在的 `NB_DetPolyRAM` 只要求存在满足输出承诺的函数。给定任意这样的函数，同样可以填入零耗时。此处没有假定这种函数一定存在。

Lean 4.24.0 的 `#print axioms` 对三条定理均返回无公理依赖。这说明当前声明不能直接承载标准复杂度类的推论。没有得出标准 TQBF 属于 P 的结论，也不影响分层程序中 [7/8 和 9/8 的读出等式](../../formalization/lean4/lean_pkg/NBvsBFPSPACEDichotomy.lean#L6496-L6507)。

建议把语义读出和复杂度推论分开表述。后者可固定程序语法、输入编码和带步数的小步关系，要求同一程序对每个输入都有一条在多项式步限内停机并输出正确位的运行。编译器也应使用相同的计费模型。只把 `time` 改为正数，或把结果和计数打包成一对，仍允许填入常数。

在仓库根目录用 Lean 4.24.0 复核，输出放在临时目录。

~~~sh
out=$(mktemp -d)
(cd formalization/lean4/lean_pkg && lean -o "$out/NBvsBFPSPACEDichotomy.olean" NBvsBFPSPACEDichotomy.lean)
LEAN_PATH="$out" lean prototypes/sprint69_structural_audit/CheckTime.lean
~~~

## 69G2 记录的峰值落在哪里

在仓库根目录执行 `python -B prototypes/sprint69_structural_audit/peaks.py`。只需 Python 标准库和本仓库已有文件。没有改动求值器或原始数据。

取 [69G2](../sprint69_highway6_siege/highway6_siege_results.json) 的 90 行中可取得输入的 37 行，共 21 个不同闭项。19 行自带 `term_db`，9 行从同表同名项补齐，9 行从 [69B4](../sprint69_highway5_pieceslp/se_dpn_highway5_results.json) 同名项补齐。脚本检查同名项一致。只用闭项、调度名和已经完成的步数驱动运行。每个 PN 在求值前分类，跑完才取该行的 `max_1q_step`（从 0 起，纯 H6 首次达到最大单查询操作数的位置）。不把超时点或 Hybrid H6+M2 的结束位置当成这个峰值。

|分类|全部已完成 PN|37 个指定峰值|样本中的结果|
|---|---:|---:|---|
|passive|2603|23|P 高 COMM|
|no-pair|7034|14|ANN|
|distinct|271|0|COMM，仍需另判高侧|
|unresolved|174|0|结构筛选未给出答案|

**如何分类。** 编译 N 尚未启动，第一次 LN 的物理事件给它一个启动号。PA、后续 LN、控制传递继承，COMM 两极各自继承。负输入未启动就记 passive。若启动号不同记 distinct。否则沿同侧前身记录双活 COMM 的事件号、对手启动号、本侧取得的槽，去掉共同前缀。若找不到跨两臂、同一对手启动、相反槽的记录，记 no-pair。这里保留所有可能的低侧记录，不使用旧高低。其余记 unresolved。

**怎样核对。** 用仓库现有 `general.Net` 编译、`colors.Net.step` 接线。独立的有限二进制栈试读在包括峰值在内的每个 PN 求三值，不用分类结果选方向。栈顶在左，升层压 0。β 旧主线为 w，正桥在 w 的像内先逆走 w 再压 0，在像外压 1，反桥取严格部分逆。沿同侧前身保存完整历史和每次 LN 升层后的后缀。两向分别从空栈出发，枚举本侧后缀，穿过主线并反走对侧完整历史。有成功的一向判高，两向全败判 ANN。此处仅用它重建有限实验，未声称该栈实现有一般多项式界。

25454 步，10082 个已完成 PN，2898 个 COMM。每行的 64 位 PN 三值摘要和 COMM 次数与原始记录一致。10 行的 pn 字段比完成数多一，符合[计数器在求值前递增、超限时退出](../sprint69_highway6_siege/run_69g2_siege.py#L198-L268)的次序。摘要不能排除碰撞，也不比较完整的活动对编号。另对第 84 行用原始分数机逐步核对了全部 235 步。该行 `max_1q_ops = 16185`，下标 233 的活动对是未启动 N 上的 P 高 COMM。

上述为有限样本观察。没有重跑 H6，没有给出加速倍数或全族渐近下界。下一轮可以保留原始统计，同时在报告中单列双活且仍未决的峰值，以及识别这些情况所需的费用。若要把筛选用于生产路径，还应在对应机器的可达性假设下证明其可靠性。
