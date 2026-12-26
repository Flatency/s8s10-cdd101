# 第一次 COMM 的来源与无权检测

针对 v4.31 的 [Track 56A](../../../formalization/lean4/lean_pkg/DRAcyclicAndBoxPairingZeroComm.lean) 和 [Track 63A](../../../formalization/lean4/lean_pkg/HighTailBetaBridgeAndMultiStepGenSplit.lean)。只讨论第一次 COMM 的检测、无权接线和 ANN/COMM 记录。下文给出前沿投影的纸笔论证。[FirstComm.lean](FirstComm.lean) 在 56A 的实际定义上检查逻辑归约，几何引理仍需形式化。

## 1. 真正需要在哪些状态证明什么

对闭项的真实执行，任取一段尚无 COMM 的前缀。在这个状态，任取一个主口相遇的正负 fan。要证的局部性质 `PrefixSafe` 是

$$
       o_P=o_N \quad\Longrightarrow\quad w(p_P)=p_N .
$$

等价地，**第一次 COMM 必定异源**。不对第一次 COMM 后的同源相遇作这个断言。56A 的 `theorem_DD_step8_postComm_sameOrigin_dupComm` 已说明那样延伸会出错。

在 [PR #8 的模型](Proof.md) 下，这只是分离定理的推论。初始键为 $(o,1)$，在第一次 COMM 前，LN、PA 和透明转送只继承键，β、ANN 和擦除不会给存活 fan 添加共轭。于是同源必同键。若第一次 COMM 同源，其两对槽元相同，违反四个槽元共同自由生成的结论。这里连 ANN 必同键的方向都不需要。

为避免把旧模型与 56A 的编译、权和调度量词直接等同，下面给出只用来源的证明。它也解释了为何在这个问题上不必先保持完整的 `ZeroCommWaveInv` 或证明每一步的 `BetaNoSelfLift`。

## 2. 针对 56A 的前沿证明（纸笔）

使用 `translateOpNet` 的闭项、任意 `HighRayShift X` 和逐步满足 `HighRayBridge w B` 的桥。由 `wireVarUsesOp`，同一 binder 的分发树是一条向右分叉的链。每个初始负 fan 有独立来源，点为 1，树内各线为恒等，深度差 $k$ 的移位在叶线上。允许不同出现独立封口，允许任意形状的这种分发树。由 `stepOpStage1`，LN 的两个 fan 后继沿用原来源，点为投回 λ 主口的点加一，PA 则取投到 APP 主口的点。ANN 同槽相接。在真实前缀里没有其他事件能新建 fan。调度中的空操作可忽略。

**时钟处理。** 归纳时允许每次 β 自己选择满足高尾条件的桥。把原 β 实际使用的桥记在该次事件上。剪枝、交换或复制该事件时沿用它。虚拟历史无需按新时钟再次调用原来的 `bridgeOf`。这是对归纳命题的加强，原来由时钟指定的每次调用都是允许的实例。事件读到的主线函数保持不变，只允许在 fan 端作等价坐标变换。

**入口。** 用 [前沿证明第 3 节](Proof.md#3-可反复归纳的语法) 的封口森林，允许表面输出线和闭 λ 根外线有额外权。给表面闭 λ 主口任意正值 $r$，相对深度 $d$ 处标 $r+d$。变量分发树的深度至少为 1，树上 fan 的点 1 严格低于标值。56A 的 `HighRayShift` 给出 $X^{-1}(y)=1+y$（$y\ge1$），故叶线恰好累加深度差。带额外权的闭 λ 可在传入的正值重新起算。进入 λ 体后的 APP 标值严格大于 1。若内部 β 主口标值为 $t,w(t)$，由 $w(t)>1$ 和 `HighRayBridge` 得 $B^{-1}(w(t))=1+t$。因此两个新拼接都保存标值。LN、PA 分别以加一和不变传送严格不等式。ANN 两端主口的点经线传送后相等，同槽拼接保存标值。以上仅用正有理数上的保序双射。

**反例和消去。** 假定存在同源第一次 COMM，取它为目标。沿 [第 2 节](Proof.md#2-只保留目标的因果历史) 只留其主线依赖树的支撑，擦除换成独立封口。树按出现次数计费，实际事件在重放表中只保留一次。取价格最小的此类反例，起始图允许上述森林且各初始 fan 的来源互异。按 [第 5 节](Proof.md#5-排除最小反例) 剥去未用表面 APP 与静止根 λ，选已用的表面 β 并提前。若没有已用表面 β，剥完只剩静止部分，不能有目标。β 不可能就是目标。提前后线价归零使目标价格严格下降。实参为封口时去掉静止分发树，使用至多一次时直接接线或另立闭根。多次使用时依次投影各分发根。

在单根投影中，记根为 $h$、闭实参为内部，其余为外部。使用 [第 4 节](Proof.md#4-消去一条前沿不必等它扫完) 的主口截面和物理槽接法。每个边界 fan 来源都是 $o_h$。边界传到内部普通单元时，普通副本转到外面，新 fan 仍属边界。两边界相遇只能 ANN。边界遇内部 fan 时，边界的点正好是截面标值，内部 fan 严格低于它，故只能 COMM。

于是，**目标以前没有一个内部 fan 能越界变成外部 fan**。全内、全外两类 fan 的来源始终来自各自初始集合，彼此以及与 $o_h$ 两两不交。这个断言只依赖此前无 COMM。目标也不可能是边界对内部 fan，因为这时两来源不同。两边界不能是目标。故目标必全内或全外。

虚拟图给两个内部副本的初始来源分别重新命名为 $(0,o),(1,o)$，与外部来源分开。内部事件两份重放，外部一次，边界步骤略过。内部的每个保留 fan 都在该份内继承重命名后的来源。外部 fan 未从内部取得来源。因此所有保留的目标前事件仍无 COMM，同源目标全内时两端取**同一份**，全外时直接保留。点与线照原投影传送，目标仍是 COMM。重命名不影响真实机器的比较，后者只读点与线。内外步骤交错不影响此论证。

投影不增加目标价格。具体地，边界碰普通单元时通向复制品主口的路径少计一次局部弧的单位开销，通向内部旧邻居的路径省去两段边界通路，边界 ANN 的同槽路径也少计一个单位。逐次应用第 4 节的局部价表即可。消完起始分发树后，各叶换入独立闭值，额外线权只落在表面输出、封口或闭 λ 的根外线。于是得到同类森林中价格严格更小的反例，矛盾。整个论证不要求所有调度都终止，也不把重放规模计作运行时间上界。

## 3. 已在 Lean 中核验的归约

对同一初图定义 `Detects` 为每条调度若无权机没有 COMM，真实机也没有 COMM。[FirstComm.lean](FirstComm.lean) 给出

* `prefix_iff_detects` 在 `HighRayShift` 与 `HighRayBridge` 下证明 `PrefixSafe ↔ Detects`。由短前缀开始，一次加上一个调度位置，利用 56A 的 `theorem_zeroComm_noweight_converse_iff_noFirstSameOriginComm`。反向则在真零 COMM 前缀后追加指定的同源 PN。无权机在此只会报告 ANN，故检测性质迫使真机也未发生 COMM。
* `zero_prefix_bisim` 从 `PrefixSafe` 及**无权**零 COMM 得到真实零 COMM、完整的 PNKind 序列相等、擦权净图相等及 56A 的计数式 $|ct|+17u$。该式按 56A 的 RAM 计数定义理解。

第 2 节是取得 `PrefixSafe` 的纸笔输入。Lean 文件未把它当作公理加入。两方向均未要求无权机在真实第一次 COMM 之后继续给出正确的方向。对真实第一次 COMM 本身可再用 56A 的 `theorem_unconditional_zero_comm_plus_diffOrigin_first_comm_detLinearRAM`。

在仓库根目录运行（Lean 4.24.0，以下为 POSIX shell，临时产物放在独立目录）

```sh
set -eu
out=$(mktemp -d)
cp formalization/lean4/lean_pkg/DRAcyclicAndBoxPairingZeroComm.lean prototypes/interleaved_fronts/Interleave/FirstComm.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD"
lean +leanprover/lean4:v4.24.0 -o DRAcyclicAndBoxPairingZeroComm.olean DRAcyclicAndBoxPairingZeroComm.lean
lean +leanprover/lean4:v4.24.0 -o FirstComm.olean FirstComm.lean
printf '%s\n' 'import FirstComm' '#print axioms Track56A.FirstComm.prefix_iff_detects' '#print axioms Track56A.FirstComm.zero_prefix_bisim' | lean +leanprover/lean4:v4.24.0 --stdin
```

## 4. 对 Sprint 63C 费用界的影响范围

[63C 源码](../../../formalization/lean4/lean_pkg/ExecutableOnlineFusedSynthesizerOpNet.lean) 的 `theorem_zero_oracle_online_cv_opNet_detPolyRAM` 显式使用 `OnlineTraceFaithful` 和 `hObsWidth`。第一处要求沿真实轨迹核对 F₂ 键等价与点等价。本文只处理首次 COMM 之前的同源方向。完整反射键的表示正确性与带 COMM 的几何分离仍需各自桥接。移除离线表提供者与卸除这些语义前提是两件事。

对第二处，$W_{\rm online}$ 界定的是 `maxGateMisses`。在空缓存下每个门 $g$ 满足

$$
M_g=|T_g^{\rm final}|+J_g ,
$$

其中 $J_g$ 是该门的累计合并数。由非负性有 $\max(\max_g |T_g^{\rm final}|,\max_g J_g)\le\max_g M_g\le\max_g |T_g^{\rm final}|+\max_g J_g$。因此开启合并时，单独给最终表长的界还差累计合并项。建议在同一批闭项、同一套开关下分别报告这三个最大值及其达到门，并区分顶层查询与递归查询。这里没有从单线分段下界推出真实在线失配下界。
