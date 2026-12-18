# 自由积反射与二面体反射的区别

取每个原始 fan 的编号 $o$ 为一个生成元，令

$$
 W=*_{o} C_2=\langle s_o\mid s_o^2=1\rangle .
$$

初始标签为 $s_o$。普通传播和 COMM 高侧保留标签，低侧两槽的标签依次为 $L$、$HLH$。每个标签都是原始生成元的共轭，因而平方为单位。约化词只需消去相邻相同字母。

## 1. 降到广义二面体会误报 ANN

在自由整数模上用反射 $R_a(x)=2a-x$ 替代生成元，初始中心取相互独立的基向量 $e_o$。因 $R_a R_b R_a=R_{2a-b}$，若高低中心为 $a,b$，低侧两个副本的中心就是 $b,2a-b$。奇长反射词的中心为各字母中心的交替和，首项取正号。

取 12 个语法节点的闭项

$$
 (\lambda z.z\,z)\;(\lambda x.x\,(x\,(\lambda y.x))) .
$$

de Bruijn 形式为 `[[[0,0]], [[0,[0,[1]]]]]`。按 [allAPP 的实际接线](../../alts1_finite_state/Main/colors.py)、根 nfrc、FIFO 和 [精确半轴语义](../BetaGeneral/general.py) 走到第 69 步。以编号直接代表生成元。活动对为 $(157,151)$，两端来源均为 6。

|端点|负侧坐标系中的点|自由积约化词|中心，基顺序为 $(1,6,8)$|
|---|---:|---|---|
|正|$19/16$|$1,6,1$|$(2,-1,0)$|
|负|$1$|$1,8,1,6,8,1,6,1,8,6,1,8,1$|$(2,-1,0)$|

两点不等，必须 COMM。两词虽不同，反射中心却同为 $2e_1-e_6$。故在任意交换群上任选各初始中心，再用同一反射公式，都会在这次查询误报 ANN。每次高低方向都由真实点序提供。此例只排除上述反射公式，没有排除其他标签表示。

## 2. 自由积可忠实表示成二阶整数矩阵

对每个 $o$ 置 $c=3o$，取

$$
 M_c=\begin{pmatrix} c & 1-c^2 \\ 1 & -c \end{pmatrix}.
$$

其平方为单位，在实射影直线上作用为 $x\mapsto c+1/(x-c)$。各区间 $I_c=(c-1,c+1)$ 两两不交，$M_c$ 把 $\infty$ 及所有 $I_d$（$d\ne c$）送入 $I_c$。任意非空约化词由右至左作用于 $\infty$ 后，落在首字母所属区间，因而不是单位。故矩阵表示忠实。矩阵维度固定并不限制整数位长。

**这个矩阵实现的最坏位长。** 按 [Ω 的六步回路](https://github.com/Flatency/s8s10-cdd101/blob/71edb40afb315c8a348882280709e329b605b2e5/prototypes/fan_observability/RackTest/Growth.md)，第 $n$ 次 COMM 前两标签按高、低记为 $H_n,L_n$，首轮为 $M_3,M_{12}$，以后为

$$
 (H_{n+1},L_{n+1})=(L_n,H_n L_n H_n).
$$

令 $T_n=H_nL_n$，则 $T_{n+1}=(L_nH_n)^2=T_n^{-2}$。矩阵 $T_1$ 的行列式为 1，迹为 $2-(3-12)^2=-79$，故两个特征值互逆，较大模长 $\rho>1$。于是 $T_n$ 的谱半径为 $\rho^{2^{n-1}}$。取最大绝对行和范数，它至少等于谱半径，且 $\|T_n\|\le\|H_n\|\|L_n\|$，所以两个输入矩阵中至少一个的最大项需要 $\Omega(2^n)$ 位。反过来，由 $T_n=T_1^{(-2)^{n-1}}$ 可知 $\log\|T_n\|=O(2^n)$。用 $H_{n+1}=H_n T_n$ 累加，得两输入矩阵的最大项位长都是 $O(2^n)$。这只约束显式写出这些整数的表示法。

## 3. 可用于复制的代数引理

若 $E,H,B$ 是一组独立二阶生成元，其中 $H$ 为单个生成元，$E,B$ 为两族，则

$$
 E,\qquad B,\qquad H B H
$$

仍是一组独立二阶生成元。这里独立指这些生成元的各个 $C_2$ 的自由积嵌入旧群。任一非空约化词按来自 $E\cup B$ 或 $HBH$ 切成极大段。前一类在旧字母中已经约化，后一类消去相邻的 $HH$ 后为 $H b H$，其中 $b$ 是 $B$ 的非空约化词。段与段之间无进一步消去。于是新词不可能表示单位。

此外，从 [群键](https://github.com/Flatency/s8s10-cdd101/blob/71edb40afb315c8a348882280709e329b605b2e5/prototypes/fan_observability/FreeRack/README.md) 取初始槽元 $a_{o,0}=1$ 和 $a_{o,1}=s_o$，再取标签为第二个槽元，即得本文更新规则。由该文单向定理，真实 ANN 的标签相等。上面的代数引理只说明整块复制替换保持独立性。交错复制还需要[一般投影和代价归纳](../Interleave/Order.md)。

## 4. 重放

在本目录执行 `python -B reflections.py`，使用 Python 3.12 标准库并保留断言。[程序](reflections.py) 在所有 PN 上核对自由积约化词、二阶矩阵、整数中心和点序。上述 69 步包含 14 次 COMM、12 次 ANN，二面体仅在最后一次失效。

另重放 [22、38 节点项](https://github.com/Flatency/s8s10-cdd101/blob/836785225276aad48f65501a29d31c5e78867aa3/prototypes/dynamic_bk/Hardness/Failure.md)、[17 和两个 15 节点项](https://github.com/Flatency/s8s10-cdd101/blob/71edb40afb315c8a348882280709e329b605b2e5/prototypes/fan_observability/RackTest/Direction.md)、[27 节点项](https://github.com/Flatency/s8s10-cdd101/blob/71edb40afb315c8a348882280709e329b605b2e5/prototypes/fan_observability/RackTest/README.md) 共 1994 步，包含 588 次 COMM、391 次 ANN。自由积判等与点序全部一致。二面体在 27 节点项的第 299、638 步误报 ANN。实验仅检验这些有限前缀。
