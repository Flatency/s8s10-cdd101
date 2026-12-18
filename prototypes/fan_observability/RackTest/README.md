# 自由群动态键的两项检验

[Ω 上的指数词长](Growth.md)给出固定闭项上的一般递推。下文另给一个局部化简算法的反例以及自由群判定的搜索结果。实验范围内未找到自由群反例。有限搜索无法证明全称命题。

## 1. 只做反向左自分配会漏判 ANN

以 $h\triangleright_i l$ 记有向三元组。在 [22 节点反例](https://github.com/Flatency/s8s10-cdd101/blob/836785225276aad48f65501a29d31c5e78867aa3/prototypes/dynamic_bk/Falsify/README.md)后，一个直接的尝试是每次生成新键前先将两个输入化简到底，然后只要能做

$$
(h\triangleright_j l)\triangleright_i(h\triangleright_j t)
\quad\longrightarrow\quad h\triangleright_j(l\triangleright_i t)
$$

就从内到外继续化简。相同子表达式按结构判等。每个成功的替换都让节点数严格下降。

取 27 个语法节点的闭项，单元素列表表示 λ，双元素列表表示应用，整数是从 0 起的 de Bruijn 指标。

    [[[0,[0,0]]],[[[[[[[1,[1,0]]]],[[[2,0],[1,0]]]],1]]]]

使用 allAPP、根 nfrc、FIFO。第 739 步活动对 $(1853,1895)$ 投影值均为 $49155/16384$，两端来源均为 7。两个化简完毕的三元组树各有 148、139 个节点。令 $F(z)=A\triangleright_1(B\triangleright_0(M\triangleright_1 z))$。适当选取这次比较中的公共子树 $A,B,M,u,v,w$，得到的两棵树恰好是

$$
F(u\triangleright_1v)\triangleright_1(F(u)\triangleright_1w),
\qquad F(u)\triangleright_1(F(v)\triangleright_1w).
$$

完整使用左自分配律可把 $F(u\triangleright_1v)$ 展开成 $F(u)\triangleright_1F(v)$，再用一次反向化简即得右式。这说明单向化简至无法继续并不能代表该等式理论。在独立字母自由群中这次比较的两个约化词相同，均有 46 个字母。全前缀共 155 次 ANN、278 次 COMM，前 738 步均通过上述局部化简判定。

[ld_witness.py](ld_witness.py) 直接从这两个化简结果中取出上述六棵公共子树并重组，逐项检查等式形式、不可再化简及节点数。另将两个群词显式展开核对。所有实际重写都用 [general.Net](../BetaGeneral/general.py) 的精确分数语义。

~~~powershell
python -B ld_witness.py
python -B growth.py
python -B free.py
~~~

## 2. 搜索范围

[probe.rs](probe.rs) 是固定精度搜索程序。原始 fan 与槽号的每种组合固定映到 $\mathrm{SL}_2(\mathbf F_{65521})$ 中的一个矩阵。键比较同时检查原始编号与矩阵。同源时，矩阵不同可以证明群词不等，矩阵相同仍需检查是否为碰撞。搜索遇到和实际判定不同的结果即停，不以键预测改写图。线权使用固定分母 $2^{92}$ 的精确算术，无法表示下一点、溢出或耗尽求值预算时停止本次前缀。各批按 FIFO、LIFO、随机调度循环，变异项允许重复。

|样本来源|运行次数|步骤|COMM|ANN|其中三元组不等的 ANN|
|---|---:|---:|---:|---:|---:|
|22 节点项及变异|240000|244080423|47149636|51567110|2627286|
|组合子及随机项|400000|320264860|69792534|79590532|5|
|三重复制项变异|120000|312169959|97171388|55195704|32449|
|合计|760000|876515242|214113558|186353346|2659740|

三批都没有报告分歧。[audit_exact.py](audit_exact.py) 另用分数语义和精确约化词重放两小批。逐步检查活动对可用、β 比较方向、fan 比较方向和群键预测。两批合计 320 条前缀、214133 步，52229 次 COMM、42713 次 ANN，其中 1031 次 ANN 的旧三元组不等。未见群键分歧。

[free.py](free.py) 用二叉树共享约化词中的相同片段，反向引用代表逆词。乘法从左词末尾和右词开头相向检查。若整块互为逆引用，可直接跳过。若引用不匹配，分解较长块或同时分解等长块，直到遇到首对无法消去的字母或一侧耗尽。相同文字可以有不同分块，故两引用不同不能直接裁决不等。判等通过把一词的逆与另一词相乘并检查空词实现。这里不假定该实现有多项式最坏时间保证。

以下命令在此目录执行，先编译探针，再做分数重放，末三行是大批次。构建命令适用于 Windows MSVC 目标的 Rust 2021。

~~~powershell
rustc --edition 2021 -C opt-level=3 -C debug-assertions=yes -C link-arg=/STACK:33554432 probe.rs
python -B audit_exact.py .\probe.exe 121 160 1100 direct
python -B audit_exact.py .\probe.exe 1018 160 1300 targeted
.\probe.exe 52509091 240000 3500 direct
.\probe.exe 1357985 400000 1400 random
.\probe.exe 4323132532 120000 5000 targeted
~~~
