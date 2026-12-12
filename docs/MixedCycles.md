# 混合因子环长的证明

[第一篇导读](A36.md) 解释了相位、自相关与全时刻排除。这里证明 $3p^k$、$5\cdot3^k$、$7\cdot3^k$ 及 35、55、65 点环的结论，并说明在一般环长上能保留哪些限制。记 $F$ 为未归一化的正号离散傅里叶变换，$w(u)$ 为向量的非零项数。下文用到两次不同的约化。

## 1. 第一次约化保留非零项数

假设某时刻均匀混合，记 $z_j=\exp(it\lambda_j)$。各项的模是 1，且 $|(Fz)_i|^2=n$。傅里叶正交性给出对任意测试向量 $u$ 成立的等式

$$
\sum_j\frac{u_j}{z_j}=\sum_i\frac{(Fu)_i}{(Fz)_i}.
$$

具体地，$(Fz)_i^{-1}=F(z^{-1})_{-i}/n$。代回右边并交换求和即可。见 [Fourier.lean](../LeanPlayground/A36/ThreePrime/Fourier.lean)。

若有一个相位超越，选择剩余特征为零的赋值环，使这个相位的乘法赋值小于 1。令 $L,M$ 是全体相位赋值的最小值和最大值。沿任意非平凡子群陪集的相位乘积都是 1，所以 $L<M$。必要时把 $t$ 换成 $-t$，使 $LM\ge1$。一个有 $k$ 项且乘积为 1 的组若包含 $h$ 个最高层元素，就有 $M^h L^{k-h}\le1$，故 $2h\le k$。

选最高层坐标 $b$，把 $z_j/z_b$ 约化到剩余域，得向量 $f$。它非零、关于下标取负对称，在每个非平凡陪集中的非零项数至多为该陪集大小的一半，并且

$$
w(f)=w(Ff).
$$

为证明最后一步，取剩余映射的有理线性截面，对所有 $n$ 次单位根的作用求和，使所得映射与傅里叶变换交换。将其作用于 $f$ 得到测试向量。对已除以 $z_b$ 的原向量用上面的等式，再取剩余类。落在最高层的坐标贡献同一个非零整数，其余坐标贡献零。剩余特征为零，故两边的个数相等。这里 $Ff$ 使用约化后的单位根。见 [Balance](../LeanPlayground/A36/Balance.lean)、[Thin](../LeanPlayground/A36/ThreePrime/Thin.lean) 和 [Leading](../LeanPlayground/A36/ThreePrime/Leading.lean)。

关于各赋值层的计数与互补支撑，可参阅 Jeff Kline 的研究笔记 [Valuation balance and local lifting for cyclic n-roots, v0.1.0](https://doi.org/10.5281/zenodo.23669925)（[源码](https://github.com/jeff-kline/cyclic-n-roots-valuation-balance/tree/v0.1.0)）。本文在 Lean 中直接构造赋值环上的加法映射，不需要曲线参数化或级数展开。

## 2. 第二次约化把傅里叶零点变成重数

写 $n=qdp$，其中 $p$ 是素数，$d$ 是 $p$ 的非负整数次幂，$\gcd(q,p)=1$。[Grid](../LeanPlayground/A36/ThreePrime/Grid.lean) 使用下标 $dp\,r+qj$，把 $f$ 排成 $q$ 行、$dp$ 列。先沿 $q$ 个行标作傅里叶变换，对每个所得模式 $\ell$ 再沿列标变换。记这一片的非零项数为 $T_\ell$。由对称性与第一步，

$$
T_{-\ell}=T_\ell,\qquad \sum_\ell T_\ell=w(f).
$$

在第一步得到的特征零域上另取一个剩余特征为 $p$ 的赋值环。用同一个非零标量缩放整张表，使每项都在环内，且至少有一项是单位。约化后的数组 $B$ 非零，它的支撑可以缩小。$T_\ell$ 始终指**第二次约化前**的频率计数。

对第 $\ell$ 个模式，把 $dp$ 项作为多项式系数。每个为零的频率提供一个不同的 $dp$ 次单位根。对应一次因子的乘积首一，因此可以在赋值环内做除法。约化后这些根全部变为 1，而 $q$ 次本原单位根保留阶数。这个多项式在 1 处至少有 $dp-T_\ell$ 重零点。

按列标模 $d$ 分块。由 $(X-1)^d=X^d-1$，每个长度 $p$ 的块都保留至少

$$
\left\lfloor\frac{dp-T_\ell}{d}\right\rfloor
=p-\left\lceil\frac{T_\ell}{d}\right\rceil
$$

阶的整除关系。若若干模式的线性组合非零，且所用模式的 $\lceil T_\ell/d\rceil$ 均不超过 $m$，第一篇的稀疏多项式引理迫使该组合至少含 $p+1-m$ 个非零项。证明见 [Collapse](../LeanPlayground/A36/ThreePrime/Collapse.lean)、[Blocks](../LeanPlayground/A36/ThreePrime/Blocks.lean) 和 [Rows](../LeanPlayground/A36/ThreePrime/Rows.lean)。

## 3. 三倍素数幂

只须处理 $p>3$，其余归入偶数或素数幂。此时 $q=3$，每列至多一项非零。三个频率片大小为 $a,b,b$，故 $a+2b\le dp$。记 $A=\lceil a/d\rceil$、$B'=\lceil b/d\rceil$。三次向上取整合计损失至多两个整数单位，故 $A+2B'\le p+2$。

在第二次约化后取一个非空的三行、$p$ 列的块。非空行的大小介于 $p+1-\max(A,B')$ 和 $(p-1)/2$ 之间。因此 $A\ge(p+3)/2$，且 $4B'\le p+1$。

两行相减消去了零模式。只要其中一行非空，两行支撑不交保证差非零，故两行大小之和至少为 $p+1-B'$。这先排除了空行。再把三个行对的不等式相加，得到

$$
2p\ \ge\ 2w(\text{块})\ \ge\ 3(p+1-B')\ \ge\ 9(p+1)/4,
$$

矛盾。见 [Count](../LeanPlayground/A36/ThreePrime/Count.lean) 和 [Transfer](../LeanPlayground/A36/ThreePrime/Transfer.lean)。于是均匀混合会迫使所有相位代数，接下来由盖尔丰德–施奈德定理排除非零时刻。

## 4. 五倍三的幂

现在 $q=5,p=3$，且 $\sum T_\ell\le5d$。取第二次约化后的一个非空 $5\times3$ 块。每行至多有一项非零。用 $x_r$ 表示行和，$\sigma_r\in\mathbb F_3$ 表示所在列，空行的列标任取。第一矩是 $y_r=\sigma_rx_r$。每列至多有两个非零项。

在 1 处取值和求导可知，$Fx$ 只能在 $T_\ell>2d$ 的模式上非零，$Fy$ 只能在 $T_\ell>d$ 的模式上非零。前一类模式至少一个，至多两个。

- 只有一个时，$x$ 是一个非零字符的常数倍。必有一个别的模式满足 $T_\ell\le d$。于是 $\sigma$ 的傅里叶变换在某个非零频率上为零。取三次幂会把频率乘以 3，遍历模 5 的所有非零频率。傅里叶反演给出 $\sigma$ 为常数，同一列有五个非零项。
- 有两个时，其余模式的大小都不超过 $d$。五行中有两行列标相同，记为 $s$。向量 $y-sx$ 在这两行都为零，且仅用两个傅里叶模式。两个不同的五阶字符的线性组合若在两点为零就恒为零。因此所有非空行都选了列 $s$，最多两行。对 $x$ 本身再用一次相同的唯一性，就得 $x=0$。

两种情形都矛盾。见 [Block](../LeanPlayground/A36/Ternary/Block.lean)、[Single](../LeanPlayground/A36/FiveThree/Single.lean) 与 [Core](../LeanPlayground/A36/FiveThree/Core.lean)。指数为零的 $C_5$ 由素数幂定理处理。

## 5. 35 点环

使用 $5\times7$ 数组。每行至多三项，每列至多两项。频率片大小记为 $a,b,b,c,c$，其中 $b\ge c$，总计至多 14。

在特征 7 下，五点傅里叶矩阵的所有方形子式都非零。大小为 1 和 2 的情形直接用字符的单射性，更大的情形用反演归约到这两种。于是选定 $k$ 行，就能用各项系数均非零的线性组合消去指定的 $k-1$ 个模式。如果有一列在这 $k$ 行中恰好出现一次，该组合一定非零。设未消去的各片大小都不超过 $m$，则这 $k$ 行的支撑并集至少含 $8-m$ 列。见 [Minor](../LeanPlayground/A36/Cycle35/Minor.lean) 与 [Rows](../LeanPlayground/A36/Cycle35/Rows.lean)。

选一个非空列，可以选出四行使该列恰好出现一次。消去零模式和较大的一对，得 $c\ge1$。单行界给出 $\max(a,b)\ge5$，与总数界合用可排除 $b=4$ 和 $b\ge7$。剩余分支如下。

| 分支 | 计数矛盾 |
| --- | --- |
| [$b\le3$](../LeanPlayground/A36/Cycle35/Dominant.lean) | 任意两种不同的行支撑至少覆盖五列。有一行至多两项，由并集界它恰有两项。剩下五列中必须放下三个三元集，任意不同的两个覆盖全部五列，且没有三重交点。这些条件互相矛盾。 |
| [$b=5$](../LeanPlayground/A36/Cycle35/Five.lean) | 非空行恰有三项，恰有一行空。三行界要求不同的非空支撑不交。若该界为 7，各非空行支撑被迫相同，违反列上界。否则原阵列有 14 项，所有列均被覆盖，七列必须能分成三元集。 |
| [$b=6$](../LeanPlayground/A36/Cycle35/Six.lean) | 此时 $a=0,c=1$。五行界排除单项列，三行界要求所有行活跃，且两个不同的非空列支撑互不相交。五行无法分成不交的二元组。 |

[Count](../LeanPlayground/A36/Cycle35/Count.lean) 合并分支，[Algebraicity](../LeanPlayground/A36/Cycle35/Algebraicity.lean) 推出相位代数性。

## 6. 55 点环

[PrimeGrid](../LeanPlayground/A36/PrimeGrid.lean) 把 $55=5\cdot11$ 化成特征 11 下的五行十一列阵列。取五点傅里叶变换后，每个模式是一个十一项向量 $v$。非零时定义它的宽度为 $11-\operatorname{ord}_{X=1}\sum_j v_j X^j$，零向量的宽度规定为零。由第 2 节，宽度不超过相应特征零频率片的大小。循环一阶差分将正宽度减一，并交换反射的奇偶性，所以非零的偶向量宽度为奇数。见 [Width](../LeanPlayground/A36/FiveRows/Width.lean)。

适当选取本原五次单位根后，五个宽度依次为 $a,b,c,c,b$，其中 $b\ge c$。每列至多两项，故 $a+2b+2c\le22$。每行至多五项，而非空行至少有 $12-\max(a,b)$ 项，所以 $\max(a,b)\ge7$。还要利用下列限制。

- 选定两行，若某列在这两行恰有一项，消去零模式后的行组合非零。这两行至少覆盖 $12-b$ 列。对三行也可消去两个模式。在 $(a,b,c)=(3,7,2)$ 时，消去两个宽度 7 的模式后，唯一宽度 3 的项保证组合不为零，故每三行至少覆盖九列。见 [Rows](../LeanPlayground/A36/FiveRows/Rows.lean)。
- 若 $a=0$，每个非空列恰有两项，且中央列为空。任给 $t\in\mathbb Z/5$，把两个宽度 $c$ 的模式线性组合，就能消掉行号之和为 $t$ 的列。余下非空列的数目要么是零，要么至少为 $12-c$。见 [Zero](../LeanPlayground/A36/FiveRows/Zero.lean)。
- 最小的一对宽度满足 $c\ge1$。若 $c=1$，这两个模式为非零常向量，每列支撑只能是 $\{0\}$ 或不含零的二元集。若再有 $\max(a,b)<11$，则第零行也必须为空。见 [Constant](../LeanPlayground/A36/FiveRows/Constant.lean)。

[Histogram](../LeanPlayground/A36/Cycle55/Histogram.lean) 把 16 种列支撑按反射归为十类。中央列为空时，反射不变的两个二元集各出现偶数次。上述约束只依赖各类的出现次数。[Count](../LeanPlayground/A36/Cycle55/Count.lean) 先分出 $c=1$ 且 $\max(a,b)<11$、$b\le4$、$(a,b)=(7,5)$ 三种情形。余下必有 $b\ge7$，再分 $a=0,1,3$。六种情形都由整数不等式排除。整个计数过程由 Lean 核验。

## 7. 七倍三的幂

令 $n=7\cdot3d$，$d=3^k$。用 $L<M$ 表示相位的最小、最大乘法赋值，按第 1 节定向使 $LM\ge1$。记最高层的七个频率片大小为 $T_l$，最低层的为 $U_l$。由于相位为偶函数且均匀混合给出 $(Fz)_i(F(z^{-1}))_i=n$，同一频率不可能一面达到 $M$、另一面达到 $1/L$。因此 [TwoEnds](../LeanPlayground/A36/ThreePrime/TwoEnds.lean) 给出

$$
T_l+U_l\le 3d\qquad(l\in\mathbb Z/7).
$$

**最高层强迫两片很大。** 每个三元组至多一项，每列至多三项，故 $\sum_l T_l\le7d$。在特征 3 下选一个非空三列块，记第 $r$ 行的值为 $x_r$，所在列的标号为 $\sigma_r\in\mathbb F_3$，空行取 $x_r=0$。和第 4 节一样，$Fx$ 只在 $T_l>2d$ 时可能非零，$F(x\sigma)$ 只在 $T_l>d$ 时可能非零。

若前者只用一个频率，$x$ 是字符的常数倍。因 3 生成模 7 的乘法群，后一组消失条件迫使标号恒定，违反列上界。若 $T_l>d$ 的频率至多三个，某个标号 $s$ 至少重复三次。七点傅里叶矩阵在特征 3 下的 [三阶子式](../LeanPlayground/A36/SevenThree/Minor.lean) 非零，故 $x(\sigma-s)$ 恒零。于是 $x$ 本身至多三项，再用一次子式即得 $x=0$。结合反射对称和总数上界，可知恰有一对 $\pm a$ 满足 $T_{\pm a}>2d$，另有一对满足 $d<T_l\le2d$。见 [Mode](../LeanPlayground/A36/SevenThree/Mode.lean)。

记 $D=(F\sigma)_a$。由 $(F\sigma)_{3l}=(F\sigma)_l^3$ 可知 $D^{728}=1$。将 $x$ 展成频率 $\pm a$ 的两个字符，再用 $F(x\sigma)$ 在零频率的消失条件消去一个系数。若 $T_{3a}\le d$，就会得到 $D^{98}=1$，进而 $D^{14}=1$，迫使标号在至多一个位置以外恒定，违反列上界。因此 $T_{3a}>d$。从 $T_{2a}\le d$ 又得 $D^{28}=1$，并推出 $x$ 七项均非零。[Label](../LeanPlayground/A36/SevenThree/Label.lean) 用标号的一阶、二阶矩排除列数 $(3,2,2)$，所以有两列各三项。见 [Constraint](../LeanPlayground/A36/SevenThree/Constraint.lean) 和 [Classify](../LeanPlayground/A36/SevenThree/Classify.lean)。

**最低层也稀疏。** 这两列的六个最大值分处六行。在每个这样的三元组中，剩余两个赋值的乘积为 $1/M$，所以第三列的六个位置都至多为 $1/(LM)$。第七项至多为 $M$，而全列乘积等于 1，得到 $(LM)^6\le M$。又 $M>1$，故 $L^2 M<1$ 且 $L^4 M^3<1$，分别排除了三元组内两个最小值和一列内四个最小值。见 [Extremes](../LeanPlayground/A36/SevenThree/Extremes.lean)。

**两端不能同时成立。** 对最低层重复分类，得到非零 $b$ 使 $U_b>2d$ 且 $U_{3b}>d$。模 7 的非零元素按正负号只有三对，乘 3 循环置换这三对。所以必有 $b=\pm a$、$b=\pm3a$ 或 $3b=\pm a$，每种情形都与 $T_l+U_l\le3d$ 矛盾。两次约化所选的三列块可以不同。见 [Paired](../LeanPlayground/A36/SevenThree/Paired.lean)。指数为零的 $C_7$ 由素数幂定理处理。

## 8. 65 点环

$65=5\cdot13$ 仍可使用[五行的公共不等式](../LeanPlayground/A36/FiveRows/Support.lean)。困难在于实际存在满足这些计数条件的支撑。证明先确定这个支撑的形状，再同时使用两个极端的傅里叶系数。

### 8.1 在特征 13 下找出列支撑

排列五阶根后记宽度为 $a,b,c,c,b$，其中 $b\ge c$，$a+2b+2c\le26$。[列计数](../LeanPlayground/A36/Cycle65/Enumeration.lean) 给出[四种情形](../LeanPlayground/A36/Cycle65/Cases.lean)。这里需要保留列的位置。将每一行的十三个值插值成次数至多 12 的多项式。循环差分使非零行的宽度恰等于插值次数加一。若非零项数加宽度恰为 14，全部根都在 $\mathbb F_{13}$，因此首一化后的系数都在 $\mathbb F_{13}$。见 [Interpolation](../LeanPlayground/A36/Cycle65/Interpolation.lean)。

[NonQR](../LeanPlayground/A36/Cycle65/NonQR.lean) 逐项分析这些插值系数。最大宽度为 9 时，两对行都被迫是偶函数，各行五项，导致中央列有四项。最大宽度为 8 时要消去常量或二次的偶部，其中 [OddTest](../LeanPlayground/A36/Cycle65/OddTest.lean) 用三阶和五阶矩检查六对列的 64 种符号选择。宽度为 11 的分支由 [Eleven](../LeanPlayground/A36/Cycle65/Eleven.lean) 排除。

余下第零行为空，第 1 行和第 2 行均为奇函数，各占六列且互不相交。[Quadratic](../LeanPlayground/A36/Cycle65/Quadratic.lean) 利用窄模式的奇次矩推出，存在 $\varepsilon\in\{1,-1\}$，两行的支撑分别为 $j^6=\varepsilon$ 和 $j^6=-\varepsilon$。这正是模 13 的非零平方与非平方两类，顺序可交换。由行上界六项，第一次约化的这两行已经饱和。回到特征零时，可额外出现的只有中心 $(0,0)$。见 [Support](../LeanPlayground/A36/Cycle65/Support.lean)。

### 8.2 两个极端的频率冲突

四个非零行各有六个最大值 $M$，因此每行第零列的值至多为 $(LM)^{-6}$。全列乘积为 1，得到 $(LM)^{24}\le M$。这保证最低层的行、列也分别至多有六项和两项。于是可以在两端使用同一套论证。见 [Extremes](../LeanPlayground/A36/Cycle65/Extremes.lean)。

非零模式中一对至少有八项，另一对至少有两项，故零频率片至多有五项，窄的一对各至多四项。[Odd](../LeanPlayground/A36/Cycle65/Odd.lean) 单独缩放各列之和，用它与窄模式偶部之间的关系再做一次模 13 约化。次数界迫使各列之和都为零，进而中心为空，同列的两个值互为相反数。两对频率片各取一个代表，记宽的为 $x$、窄的为 $y$，它们均为奇函数且 $w(x)+w(y)=12$。

记 $\chi$ 为模 13 的二次特征。两种行支撑之间的切换在傅里叶侧表现为与 $\chi$ 卷积。[Gauss](../LeanPlayground/A36/Cycle65/Gauss.lean) 和 [Paley](../LeanPlayground/A36/Cycle65/Paley.lean) 给出某个模 13 约化为零的数 $d$，使得

$$
x_i=0\quad\Longleftrightarrow\quad
d y_i+\sum_j\chi(i-j)y_j=0.
$$

把相反的下标合并，得到矩阵 $L_{ij}=\chi(i-j)-\chi(i+j)$。若 $y$ 只有一对非零项，则 $x$ 只有八项，合计小于 12。所以窄片恰有两对。两端的宽片若在相同频率，各八项无法在十三个位置中互不相交。若宽窄交换，则一端的两对窄片支撑必须落在另一端宽片的零点中，反过来也一样。由此选出的二阶子式必须为零，而[内核核验的有限引理](../LeanPlayground/A36/Cycle65/MinorCheck.lean) 证明相应子式模 13 非零。完整拼接见 [Minor](../LeanPlayground/A36/Cycle65/Minor.lean)、[Joint](../LeanPlayground/A36/Cycle65/Joint.lean) 和 [Algebraicity](../LeanPlayground/A36/Cycle65/Algebraicity.lean)。

## 9. 单个极值层的信息有哪些局限

[AllLevels](../LeanPlayground/A36/AllLevels.lean) 对每个阈值都给出计数相等。使用特征零赋值球上的有理线性投影，对单位根作用求和，再代入第 1 节的等式。若原向量与其变换都是偶函数，且 $n$ 为奇数，则只有下标零没有配对。阈值计数的奇偶性决定零下标是否在这一侧。因此 $(Fz)_0$ 和 $z_0$ 对所有这些赋值的大小相等。若其商超越，可选赋值将它送入极大理想，矛盾。由此得到 [零频比值的代数性](../LeanPlayground/A36/ZeroRatio.lean)。

[LayerPairing](../LeanPlayground/A36/LayerPairing.lean) 把第 1 节的倒数配对保留到每一个赋值层。在两侧取同一个阈值，测试向量和它的傅里叶变换只需分别在对应阈值以上或恰在该层有支撑。把测试向量提升后代入配对等式，阈值以上的项在约化时消失，留下的只有该层的商。在最高层，这对所有不扩大两侧支撑的测试向量都成立。

[Separation](../LeanPlayground/A36/Separation.lean) 给出另一条判据。任取三个不同的特征值 $\lambda_a,\lambda_b,\lambda_c$。奇数环上两个谱间隙之比代数且无理，因此在非零时刻，$z_a/z_b$ 和 $z_a/z_c$ 至少一个超越。假设前者超越，选赋值使 $v(z_a)<v(z_b)$。用 $v(z_a)$ 切分所有坐标，可以找到两个偶向量满足以下条件。

- 两向量的支撑互补。第一个含 $b$ 且不含 $a$。
- 傅里叶变换后仍然互补，且各自的支撑大小不变。
- 从支撑两侧各取一个等长的非空下标列表，即使允许重复，两组特征值之和也不可能相等。否则两侧的相位乘积相等，但一侧每个因子的赋值都严格小于另一侧。

若对某个三元组能排除两种分离方式，[Results](../LeanPlayground/A36/Results.lean) 中的 `noMixing_of_no_split` 即可完成相应环长的反证。[一般证明](../README.md) 对多个高度层同时计数，绕开了逐个三元组排除分离方式的问题。零频比值涉及一整个指数和，也不能直接用它推出两个单独相位的代数性。

### 两个检验推广思路的例子

[独立脚本](../checks/support_examples.py) 用整数多项式除法核验下面的数据。对有理系数向量，某个 $d$ 阶本原单位根是其多项式的根，当且仅当第 $d$ 个分圆多项式整除它。借此能精确计算傅里叶支撑，不需要浮点阈值。以下两个例子都只是辅助向量，不能据此断言任何环存在均匀混合。此节的示例没有参与 Lean 证明。

1. **长度 1015**。偶向量 $f$ 在每个非平凡陪集中占据少于一半位置，且 $w(f)=w(Ff)=343$。但 $Ff$ 在所有本原频率为零，所以 $\sum f_j\lambda_j=0$，而 $\sum f_j=-10$。这违反了 [Face](../LeanPlayground/A36/Face.lean) 要求的整数关系。
2. **长度 3913**。偶向量的两种支撑大小都是 888。脚本还构造了一个整数高度 $h$，每个素数阶陪集上的和为零，最高层恰为该支撑。于是 $h$ 的傅里叶支撑只含本原频率。若整数向量 $d$ 满足 $\sum d_j\lambda_j=0$，由分圆域自同构，$d$ 的偶部在所有本原频率上变换为零，故 $\sum d_j h_j=0$。当 $d$ 支撑在最高层时，这就给出 $\sum d_j=0$。所以仅加入最高层的整数关系仍然不够。

第二个例子里的**这个特定高度**仍可排除。其最低层有 324 项，在 $7\times13\times43$ 的坐标中落在宽度分别为 $3,7,18$ 的三个循环区间内。平移后任意一个支撑在该区域内的非零向量对应一个各变量次数至多为 $2,6,17$ 的多项式。对最高次项系数逐变量应用一元根数界，它在单位根网格上至少有 $(7-2)(13-6)(43-17)=910$ 个非零值。对倒数相位取最高层却要求恰好 324 个。这也说明需要保留其他层的信息。
