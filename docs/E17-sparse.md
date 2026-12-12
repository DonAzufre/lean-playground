# 两类可分操作的精确蒸馏率

[结论表](../README.md) · [E17 的题面与形式化范围](E17.md) · [有限副本定理](../LeanPlayground/E17/SparseExact.lean) · [零误差速率](../LeanPlayground/E17/SparseZeroRate.lean)

从 $n$ 份反对称态 $\rho_n=\alpha_d^{\otimes n}$ 出发，目标为 $k$ 对 Bell 态，局域输出维数 $m=2^k$。对 $d\ge 2$，记 $b=d/(d-1)$。Lean 证明了下列两类可分操作的固定长度速率都等于 $\log_2 b$。**即使要求每个充分大的块长都精确输出 $\lfloor Rn\rfloor$ 对 Bell 态，速率上确界也相同。**

两类操作都由有限族 $K_\ell=A_\ell\otimes B_\ell$ 给出，满足 $\sum_\ell K_\ell^\dagger K_\ell=I$。限制针对固定计算基下的矩阵行。

- [双方行稀疏](../LeanPlayground/E17/Sparse.lean)要求每个 $A_\ell,B_\ell$ 每行至多有一个非零元。不同的行可以选中同一列。
- [单方行分解](../LeanPlayground/E17/ProductPack.lean)只要求 $A_\ell$ 的每一行能写成 $n$ 个单副本行向量的张量积。各行和各分支可以用不同的因子，$B_\ell$ 的行任意。带权计算基向量具有这种分解，所以第一类包含于第二类。

在这两类操作中，能从 $n$ 份输入精确制备**一对** Bell 态的充要条件都是 $b^n\ge 2$。例如，三维时两份输入就足够。构造验证了联合 Kraus 族的完备性，能给出一般可分操作的下界。它没有给出双向 LOCC 的局域测量树。

## 1. 双方行稀疏时的上界

令 $V_n=[d(d-1)]^n$。对输出矩阵 $S$，未归一化 Bell 重叠记作 $W(S)=\operatorname{Re}\sum_{i,j} S_{ii,jj}$，Bell 测试通过概率为 $W(S)/m$。输入矩阵每项模长至多 $1/V_n$。对一个分支 $K=A\otimes B$，将两方的第 $i$ 行非零振幅写为 $a_i,b_i$，零行可补零振幅。于是

$$
W(K\rho_n K^\dagger)\le
\frac{(\sum_i|a_i b_i|)^2}{V_n}\le
\frac{\operatorname{Tr}(A^\dagger A)\operatorname{Tr}(B^\dagger B)}{V_n}.
$$

对全部分支求和，最后一个分子等于 $\operatorname{Tr}(K^\dagger K)$，故其总和由保持迹条件确定为 $d^{2n}$。故 $W(S)\le b^n$。若操作误差至多 $\delta$，用 Bell 投影作测试就得到 $m(1-\delta)\le b^n$。见 [SparseUpper](../LeanPlayground/E17/SparseUpper.lean)。

## 2. 放宽到 Alice 的行跨副本分解

对行向量 $a,b'$ 定义非负数

$$
Q_n(a,b')=(a\otimes b')\rho_n(a\otimes b')^\dagger .
$$

[ProductDiagonal](../LeanPlayground/E17/ProductDiagonal.lean) 的 `diagonal` 证明，若 $a$ 跨副本分解，则

$$
V_n Q_n(a,b')\le \|a\|_2^2\|b'\|_2^2.
$$

关键是将 Alice 的第一个因子拆出，写 $a=u\otimes v$。按 Bob 第一个输入符号 $j$ 将 $b'$ 分成行 $b'_j$。把首份输入 $\alpha_d=(I-F)/[d(d-1)]$ 的恒等项和交换项分别展开，得到

$$
d(d-1)Q_n(a,b')
=\|u\|_2^2\sum_j Q_{n-1}(v,b'_j)
-Q_{n-1}\!\left(v,\sum_j\overline{u_j}\,b'_j\right).
$$

最后一个二次型非负，舍去它即得上界。对前一项逐行使用归纳假设，再用 $\sum_j\|b'_j\|_2^2=\|b'\|_2^2$ 就完成归纳。零副本时两行都是标量，等式直接成立。

令 $T=K\rho_nK^\dagger$，$a_i,b'_i$ 为 $A,B$ 的第 $i$ 行。因为 $T$ 半正定，$\operatorname{Re}T_{ii,jj}\le\sqrt{T_{ii,ii}T_{jj,jj}}$。将对角元 $T_{ii,ii}=Q_n(a_i,b'_i)$ 的界代入并用柯西不等式，得到

$$
V_n W(T)\le\left(\sum_i\|a_i\|_2\|b'_i\|_2\right)^2
\le\operatorname{Tr}(A^\dagger A)\operatorname{Tr}(B^\dagger B).
$$

[ProductLeaf](../LeanPlayground/E17/ProductLeaf.lean) 证明分支不等式，[ProductPack](../LeanPlayground/E17/ProductPack.lean) 的 `total` 与 `ProductBlock.bound` 再次得到 $W(S)\le b^n$ 和 $m(1-\delta)\le b^n$。单副本时任意行都满足分解条件，因此 `ProductTP.single` 对所有完备的可分操作都成立。

## 3. 允许误差趋零的构造

先看一个按行独立掷硬币的抽样法。它给出趋零误差的下界，也说明下一节需要如何修改抽样才能得到精确输出。

每个坐标先均匀选一条有向边 $(u,v)$，其中 $u\ne v$。以 $2/d$ 的概率对每个输出行独立掷公平硬币，以硬币决定是否交换 $u,v$。其余情形全部保持原方向。记第 $i$ 行得到 $(X_i,Y_i)$，相应的正负号为 $a_i$，交换时取负号。跨坐标独立重复，把行符号相乘。

- 同行的两端均匀分布在逐坐标不同的字符串对上。每个支撑点的概率为 $c=1/V_n$。
- 异行的 $X_i,Y_j$ 在所有字符串对上均匀分布，每个点概率为 $r=d^{-2n}$。
- 对固定的抽样结果，每个坐标的所有行都使用同一条无序边。行符号恰好抵消反对称态的符号，故任意两行对 Bell 重叠的贡献系数都等于 $c$。

[单坐标抽样](../LeanPlayground/E17/SparseSample.lean) 和 [张量化](../LeanPlayground/E17/SparsePower.lean) 验证这三条性质。

令每个抽样结果为一个 Kraus 分支，权重为 $w$。Alice 第 $i$ 行选择列 $X_i$，振幅取 $\sqrt{tw}\,a_i$。Bob 第 $i$ 行选择列 $Y_i$，振幅为一。取

$$
t=\frac{1}{m(c+mr)} .
$$

这族算子的总效应是对角矩阵。每个对角元由同行、异行两部分组成，至多为 $t(mc+m^2r)=1$。重复列按重数计入。用计算基上的乘积算子补齐剩余对角元，得到保持迹操作。补齐前的未归一化 Bell 重叠已经达到 $tm^2c$，补齐后它不会减小。

因此 Bell 测试通过概率至少为 $1/(1+mr/c)$。操作距离至多 $2\sqrt{mr/c}$。取 $m=2^{\lfloor Rn\rfloor}$，任意 $0\le R<\log_2 b$ 都使误差趋于零。见 [SparsePack](../LeanPlayground/E17/SparsePack.lean)、[SparseFill](../LeanPlayground/E17/SparseFill.lean) 与 [SparseLower](../LeanPlayground/E17/SparseLower.lean)。结合上界，[SparseRate](../LeanPlayground/E17/SparseRate.lean) 的 `sparse_rate` 和 [ProductPack](../LeanPlayground/E17/ProductPack.lean) 的 `ProductRows.rate` 确定了两类操作的趋零误差速率。

## 4. 用随机二元线性码消除误差

**有限副本充分条件**为

$$
2(2^k-1)\le b^n.
$$

在此条件下，[SparseExact](../LeanPlayground/E17/SparseExact.lean) 的 `sparse_exact` 构造一个完整的双方行稀疏可分操作，精确输出 $k$ 对 Bell 态。

### 用线性形式选择方向

把 $m=2^k$ 个行标签视作 $\mathbb F_2^k$ 中的向量。对每个坐标独立抽取一个线性形式，以概率 $2/d$ 均匀抽取 $z\in\mathbb F_2^k$ 并使用 $i\mapsto z\cdot i$，其余情形使用零形式。仍独立均匀抽取有向边，按线性形式的取值决定各行的方向，并保留相应的符号。每个非零差 $s=i-j$ 在均匀抽取的线性形式下取值为一的概率是 $1/2$，故该坐标区分 $i,j$ 的概率为 $1/d$。见 [SparseDesign](../LeanPlayground/E17/SparseDesign.lean) 与 [SparseHash](../LeanPlayground/E17/SparseHash.lean)。

异行的方向相同时，$(X_i,Y_j)$ 在该坐标均匀取不同端点的有序对。方向相反时，它均匀取两个端点相同的有序对。两种情形的概率分别为 $(d-1)/d$ 和 $1/d$，所以每个指定有序对的概率都是 $1/d^2$。重复 $n$ 次，异行的点概率仍为 $r=d^{-2n}$，而任一非零差在所有坐标都未被区分的概率是

$$
q=(1-1/d)^n=b^{-n}.
$$

见 [SparseDesignOne](../LeanPlayground/E17/SparseDesignOne.lean) 与 [SparseDesignPower](../LeanPlayground/E17/SparseDesignPower.lean)。

### 保留能区分所有行的码

将 $n$ 个线性形式合成映射 $C\colon\mathbb F_2^k\to\mathbb F_2^n$。任意两行的码字是否相同只取决于它们的差。对 $m-1$ 个非零差取并集界，得到

$$
\Pr[\ker C\ne\{0\}]\le(m-1)q\le \tfrac12 .
$$

[SparseNoCollision](../LeanPlayground/E17/SparseNoCollision.lean) 的 `Design.condition` 取 $C$ 为单射的条件分布。抽边过程保持不变，所以同行点概率仍至多为 $c$。异行每个点的概率至多增至 $2r$。这个条件化步骤用于预先确定 Kraus 族的权重，信道运行时无须筛选测量结果。

### 分别控制两类输入基向量

单射保证任意 $i\ne j$ 至少在一个坐标方向相反。该坐标上 $X_i$ 与 $Y_j$ 相同，因此 $\rho_n$ 在交叉输入 $(X_i,Y_j)$ 上的对角元必为零。同行输入 $(X_i,Y_i)$ 的对角元恒为 $c>0$。于是对每个固定输入基向量，总效应的对角元只会收到下列一类贡献。

- 输入态对角元非零时，至多有 $m$ 个同行标签对贡献，每对的点概率至多为 $c$。
- 输入态对角元为零时，至多有 $m(m-1)$ 个异行标签对贡献，每对的点概率至多为 $2r$。

因为 $c/r=b^n$，有限副本条件恰好保证 $2m(m-1)r\le mc$。这次可以取 $t=1/(mc)$。总效应仍不超过恒等矩阵，而补齐前的 Bell 重叠已达到 $tm^2c=m$。补齐后输出为迹一的半正定矩阵，故通过 Bell 测试的概率恰为一。见 [SparseExactPack](../LeanPlayground/E17/SparseExactPack.lean) 的 `Sampler.exact`。

[ZeroTest](../LeanPlayground/E17/ZeroTest.lean) 的 `testClose.eq_bell` 将零误差转为矩阵等式。令 $P=\Phi_m$ 为 Bell 投影，$Q=I-P$。由 $\operatorname{Tr}(PS)=1$ 得 $\operatorname{Tr}(Q^\dagger S Q)=0$。每个对角元都非负，故 $Q$ 的每一列都落在 $S$ 的核中。于是 $S=PSP=P$。[SparseZeroRate](../LeanPlayground/E17/SparseZeroRate.lean) 的 `sparse_exact_output` 给出所有分支求和后的等式

$$
\sum_\ell K_\ell\rho_n K_\ell^\dagger=\Phi_{2^k}.
$$

## 5. 一对 Bell 态的判据与零误差速率

在这两个受限模型中，精确输出 $k$ 对的必要条件是 $2^k\le b^n$。当 $k=1$ 时，充分条件也化成 $2\le b^n$。[SparseExact](../LeanPlayground/E17/SparseExact.lean) 中的 `sparse_one_iff` 与 `product_one_iff` 分别证明了两个受限模型的充要条件。对于 $k>1$，上述必要条件与充分条件之间仍有间隙。

例如 $d=3$ 时，$3/2<2$，单副本上界排除了用任意可分操作精确输出一对 Bell 态的可能。两份输入已有 $(3/2)^2=9/4\ge2$，`qutrit_two_exact` 因而得到 `sepBlock 2 1 0`。

[零误差速率](../LeanPlayground/E17/SparseZeroRate.lean) `zeroRate` 要求对所有充分大的 $n$ 精确制备 $\lfloor Rn\rfloor$ 对。若 $0\le R<\log_2 b$，则

$$
\frac{2(2^{\lfloor Rn\rfloor}-1)}{b^n}
\le 2\left(\frac{2^R}{b}\right)^n\longrightarrow 0 .
$$

有限副本充分条件最终总会满足。零误差速率又受趋零误差速率的上界约束。因此 `sparse_zero_rate` 与 `product_zero_rate` 给出

$$
D_{d,0}^{\mathrm{row}}=D_{d,0}^{\mathrm{prod}}
=D_d^{\mathrm{row}}=D_d^{\mathrm{prod}}
=\log_2\!\left(\frac{d}{d-1}\right).
$$

等式给出了速率上确界。将行稀疏操作视作一般可分操作，可得 $D_3^{\mathrm{SEP}}\ge\log_2(3/2)$。回到 [E17 的双向 LOCC 模型](E17.md)，每条消息对应的局域仪器都必须在相应节点完备。[两份三维输入的分离定理](E17-grid.md) 已排除终端算子行稀疏的精确局域实现。允许任意终端算子的情况和上述渐近下界能否由双向 LOCC 达到，仍需另行论证。
