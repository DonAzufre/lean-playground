# 行稀疏可分操作的精确速率

[结论表](../README.md) · [形式化定义](../LeanPlayground/E17/Sparse.lean) · [速率定理](../LeanPlayground/E17/SparseRate.lean)

一个保持迹的可分操作由有限乘积 Kraus 算子族 $A_i\otimes B_i$ 给出。额外要求在固定的输入、输出计算基下，每个 $A_i,B_i$ 的每一行至多有一个非零元。不同的行可以选中同一列。

在这一限制下，Lean 证明了固定输出长度、误差趋零的精确速率为

$$
D_d^{\mathrm{row}}=\log_2\!\left(\frac{d}{d-1}\right),\qquad d\ge2.
$$

这也给出一般可分操作的下界，特别是 $D_3^{\mathrm{SEP}}\ge\log_2(3/2)$。操作的完备性是在整个乘积空间上验证的。构造没有提供将联合索引分解成双方局域消息树的办法，因此不能把它计入双向 LOCC 的可达速率。

## 上界

令 $V=[d(d-1)]^n$。输入矩阵每项模长至多 $1/V$。对一个分支，将两方的第 $i$ 行非零振幅写为 $a_i,b_i$，零行可补零振幅。未归一化 Bell 重叠至多为

$$
\frac{(\sum_i|a_i b_i|)^2}{V}\le
\frac{\operatorname{Tr}(A^\dagger A)\operatorname{Tr}(B^\dagger B)}V .
$$

对全部分支求和，分子的总和由保持迹条件确定为 $d^{2n}$。若目标维数为 $m$，通过 Bell 测试的概率因此不超过 $(d/(d-1))^n/m$。见 [SparseUpper](../LeanPlayground/E17/SparseUpper.lean)。

## 构造

每个坐标先均匀选一条有向边 $(u,v)$，其中 $u\ne v$。以 $2/d$ 的概率对每个输出行独立掷公平硬币，以硬币决定是否交换 $u,v$。其余情形全部保持原方向。记第 $i$ 行得到 $(X_i,Y_i)$，相应的正负号为 $a_i$，交换时取负号。跨坐标独立重复，把行符号相乘。

- 同行的两端均匀分布在逐坐标不同的字符串对上。每个支撑点的概率为 $c=1/V$。
- 异行的 $X_i,Y_j$ 在所有字符串对上均匀分布，每个点概率为 $r=d^{-2n}$。
- 对固定的抽样结果，每个坐标的所有行都使用同一条无序边。行符号恰好抵消反对称态的符号，故任意两行对 Bell 重叠的贡献系数都等于 $c$。

[单坐标抽样](../LeanPlayground/E17/SparseSample.lean) 和 [张量化](../LeanPlayground/E17/SparsePower.lean) 验证这三条性质。

令每个抽样结果为一个 Kraus 分支，权重为 $w$。Alice 第 $i$ 行选择列 $X_i$，振幅取 $\sqrt{tw}\,a_i$。Bob 第 $i$ 行选择列 $Y_i$，振幅为一。取

$$
t=\frac{1}{m(c+mr)} .
$$

这族算子的总效应是对角矩阵。每个对角元由同行、异行两部分组成，至多为 $t(mc+m^2r)=1$。重复列按重数计入。用计算基上的乘积算子补齐剩余对角元，得到保持迹操作。补齐前的未归一化 Bell 重叠已经达到 $tm^2c$，补齐只会增加它。

因此 Bell 测试通过概率至少为 $1/(1+mr/c)$。操作距离至多 $2\sqrt{mr/c}$。取 $m=2^{\lfloor Rn\rfloor}$，任意 $R<\log_2(d/(d-1))$ 都使误差趋于零。见 [SparsePack](../LeanPlayground/E17/SparsePack.lean)、[SparseFill](../LeanPlayground/E17/SparseFill.lean) 与 [SparseLower](../LeanPlayground/E17/SparseLower.lean)。
