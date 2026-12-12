# 从独立相位到多素因子环长的全时刻排除

[主定理](../LeanPlayground/A36/Results.lean) `cycleGraph_noMixing_five_factors` 证明，对任意 $n\ge 5$，只要 $n$ 是偶数或至多有五种不同素因子，就没有实数时刻能使环图从任一起点精确均匀混合。各素因子的指数没有上限。

下面集中讲奇数且至少有两种素因子的情形。偶数和素数幂见[基础导读](A36.md)。假设时刻 $t$ 均匀混合，令 $z_j=\exp(it\lambda_j)$，傅里叶变换 $F$ 不归一化。时刻零已排除，且此时 $4\mid\varphi(n)$、$\varphi(n)\ge8$。[超越次数下界](HalfRank.md) 保证 $z$ 中至少能选出 $r=\varphi(n)/4$ 个代数独立的坐标。下文也允许 $r$ 更大。

## 1. 让很多独立坐标同时到达极值

将 $z$ 和逐项倒数 $z^{-1}$ 拼成一个向量 $x$。取在所有坐标上超越的辅助数 $u$，构造分次代数

$$
A=\mathbb Q[u,ux_1,\ldots,ux_{2n}].
$$

$u$ 在 $A$ 中不可逆，且 $A$ 的超越次数至少为 $r+1$。在 $u=0$ 的纤维上可以找到一个素理想 $P$，使 $A/P$ 仍有至少 $r$ 个代数独立的坐标。这里使用诺特正规化、主理想定理与素理想的下降性质。见 [Cone](../LeanPlayground/A36/Flags/Cone.lean)、[Fiber](../LeanPlayground/A36/Flags/Fiber.lean)。

取支配 $A_P$ 的赋值环 $V$。采用乘法记号，环内元素的值至多为 1。令 $M=|u|_V^{-1}>1$，每个 $|x_i|_V\le M$。在剩余域中，$u$ 消失，因而那 $r$ 个独立坐标只能来自 $ux_i$，对应的 $|x_i|_V$ 都恰好为 $M$。

再在剩余域上取赋值，利用独立坐标上单项式的字典序区分这些坐标。提升后得到更细的赋值环 $W\subseteq V$，保留所有原来的严格不等式，又在这个共同极值上区分出至少 $r$ 个不同的值。两次剩余特征均为零。见 [Residue](../LeanPlayground/A36/Flags/Residue.lean)、[Refinement](../LeanPlayground/A36/Flags/Refinement.lean)、[Infinity](../LeanPlayground/A36/Flags/Infinity.lean)。

## 2. 两端合计至少有 $r$ 个独立偶函数

设 $S$ 是 $z$ 中粗赋值为 $M$ 的位置，$T$ 是 $Fz$ 中粗赋值至少为 $M$ 的位置。在时间 $-t$ 对 $z^{-1}$ 同样定义 $U,Y$。记 $a,b$ 为 $S,U$ 内各自的细赋值层数。

- $a+b\ge r$。由于 $(Fz)_j(F(z^{-1}))_j=n$ 且 $|n|_V=1$，有 $T\cap Y=\varnothing$。
- 任取 $p\mid n$ 为奇素数。每一条步长 $n/p$ 的 $p$ 点线上，相位乘积为 1，所有粗赋值都在 $[1/M,M]$ 内。故 $S$ 和 $U$ 各自在线上至多占 $(p-1)/2$ 个位置。
- $|S|=|T|$，且存在 $a$ 个线性独立的复偶函数，其支撑在 $S$ 内、傅里叶支撑在 $T$ 内。对 $U,Y,b$ 同理。

最后一点用到[阈值截取](../LeanPlayground/A36/Cuts.lean)。将有限多个值按细赋值排序，在每一个不同层的下方截取一次。截取所得向量的非零位置恰为门槛上方的位置，变换后也有同样的性质，两侧非零项数相等。每次降低门槛都会新增一个原来为零的坐标，从而给出三角形的线性独立性证明。见 [Cumulative](../LeanPlayground/A36/Flags/Cumulative.lean)、[Extremes](../LeanPlayground/A36/Flags/Extremes.lean)。以上结论合在 [Obstruction](../LeanPlayground/A36/Flags/Two.lean) 中。

## 3. 单个素数方向能容纳多少个独立函数

令 $k=dp$ 是整除 $n$ 的最大 $p$ 次幂，$n=mk$。在互素坐标 $\mathbb Z_m\times\mathbb Z_k$ 中，固定第一坐标 $j$，记 $T$ 在这条线上的点数为 $t_j$。置

$$
\alpha_p=\frac{p-1}{2p},\qquad B=(1-\alpha_p)k,\qquad
E_k(T)=\sum_j\max(0,t_j-B).
$$

若全部 $t_j\le B$，符合支撑条件的函数只能为零。为看清原因，先将函数整体缩放，在剩余特征 $p$ 下保留至少一个非零项。部分傅里叶多项式在约化前有至少 $k-B=d(p-1)/2$ 个不同的根，这些根约化后都变成 1。因为 $(X-1)^d=X^d-1$，沿 $m$ 方向反演后，按指数模 $d$ 分组的每个小多项式都在 1 处有至少 $(p-1)/2$ 重的零点。每个小多项式的次数小于 $p$，非零项数却至多为 $(p-1)/2$，由稀疏多项式的重数界只能全为零，矛盾。见 [Collapse](../LeanPlayground/A36/Flags/Collapse.lean)。

一般情形下，每条线只需观测超出 $B$ 的那些频率。若这些观测值全为零，就回到上一段，所以观测是单射。偶性允许在 $j,-j$ 两条线上只观测一侧，中央线最多多付一个计数单位。于是

$$
2a\le E_k(T)+[t_0>B],\qquad
2(a+b)\le E_k(T)+E_k(Y)+1.
$$

第二式利用了 $T,Y$ 不相交，中央线无法同时超额。见 [Trim](../LeanPlayground/A36/Flags/Trim.lean)、[Dimension](../LeanPlayground/A36/Flags/Dimension.lean)、[Capacity](../LeanPlayground/A36/Flags/Capacity.lean)。

由 $E_k(T)\le\alpha_p|T|\le n\alpha_p^2$ 及 $Y$ 的同一估计，推出

$$
\frac{\varphi(n)}n\le (1-1/p)^2.
$$

否则两个整数超额都至多为 $\varphi(n)/4-1$，与 $4(a+b)\ge\varphi(n)$ 矛盾。若 $n=p^i q^j$、$p<q$ 且 $i,j>0$，则 $\varphi(n)/n=(1-1/p)(1-1/q)$ 严格超过右侧。这样就排除了全部两素因子情形。见 [no_two](../LeanPlayground/A36/Flags/Two.lean)。

## 4. 三个方向不能同时达到各自的上界

若 $n=A B C$，其中 $A,B,C$ 分别为 $p<q<\ell$ 的正整数次幂，令 $H_k(T)=\sum_j t_j^2/k$，此处 $k$ 依次取 $A,B,C$。对 $0\le x\le1$ 有 $(x-1+\alpha_p)_+\le\alpha_p x^2$。代入 $x=t_j/k$，在 $p$ 方向得到

$$
(2(a+b)-1)/\alpha_p\le H_A(T)+H_A(Y).
$$

另两个方向也成立。另一方面，$H_A(T)$ 是沿 $A$ 方向平均后的指示函数的平方范数。在傅里叶域，平均只保留频率为 $A$ 的倍数的项。三个方向相加，只有零频出现三次，其余频率至多出现两次。由帕塞瓦尔恒等式得到

$$
H_A(T)+H_B(T)+H_C(T)\le 2|T|+|T|^2/n.
$$

见 [Pair](../LeanPlayground/A36/Flags/Pair.lean) 与 [EfronStein](../LeanPlayground/A36/Flags/EfronStein.lean)。将两端的估计相加，并用 $|T|,|Y|\le n\alpha_p$，得到必要条件

$$
(\varphi(n)/2-1)(1/\alpha_p+1/\alpha_q+1/\alpha_\ell)
\le 2n\alpha_p(2+\alpha_p).
$$

但 $p\ge3$、$q\ge p+2$、$\ell\ge q+2$ 使左边严格大于右边。具体地，令 $X=1-1/p$，类似定义 $Y',Z$ 对应 $q,\ell$。由 $Y'\ge X+(1-X)^2$ 和 $Z\ge X+3(1-X)^2/2$ 配方得 $XY'+XZ+Y'Z\ge X(2+X/2)+1/8$。乘以 $n\ge105$ 后，多出的 $n/8$ 超过三项倒数之和的上界 9。见 [TripleBound](../LeanPlayground/A36/Flags/TripleBound.lean) 与 [no_three](../LeanPlayground/A36/Flags/Three.lean)。

## 5. 前三种情形给出的界

因此任何 $n\ge5$ 的反例都必须是至少有四种素因子的奇数，故 $n\ge3\cdot5\cdot7\cdot11=1155$。这一推论来自[素因子分解](../LeanPlayground/A36/Flags/ThreeShape.lean)，无需逐个枚举。结合 3 和 4 点环的显式时刻，即得 `cycleGraph_mixing_iff_of_lt_1155`。接下来的两节分别引入互补方向的平均和模 3 的行分解。

## 6. 四种素因子与互补方向

接下来把结论推广到四种素因子。先设最小素因子 $p\ge 5$，设 $n=A B C D$ 是四个互素素数幂的乘积，$t_0=\alpha_p$。延续上面的记号，$X=|T|\le nt_0$。选取其中一个素数幂 $k$，相应素数记为 $q$，置 $m=n/k$。除了 $H_k(T)$，还要估计互补方向的 $H_m(T)$。

取 $k$ 线为横行、$m$ 线为竖列。记第 $i$ 列被 $T$ 占据的比例为 $x_i$。则 $X-H_m(T)$ 等于在每个被占据的位置上把 $1-x_i$ 加起来。在含有 $t_j$ 个点的行上，这个和至少是

$$
(t_j-kX/n)_+\ \ge\ (1-X/n)\,\frac{(t_j-k(1-\alpha_q))_+}{\alpha_q}.
$$

后一不等式在 $t_j=k$ 时取等，且 $1-X/n\ge\alpha_q$。结合第 4 节的估计就得到

$$
X-H_k(T)+H_m(T)-X^2/n
\le 2X-X^2/n-(2-t_0)E_k(T)/\alpha_q .
$$

见 [Complement](../LeanPlayground/A36/Flags/Complement.lean) 和 [AxisCost](../LeanPlayground/A36/Flags/AxisCost.lean)。

对四个方向求和，左边至少为 $2(X-X^2/n)$。这是因为任何非零频率要么不被至少两个方向的长度整除，要么恰好只缺一个方向，且在那个方向的互补平均中再被计入一次。见 [Anova](../LeanPlayground/A36/Flags/Anova.lean)。将 $T,Y$ 的不等式相加，利用 $2(a+b)-1\le E_k(T)+E_k(Y)$，得到

$$
(\varphi(n)/2-1)(2-t_0)\sum_{q\mid n,\ q\text{ 素}}\frac1{\alpha_q}
\le 4nt_0(3-t_0).
$$

对于四个递增的奇素数且首项至少为 5，这与 [FourBound](../LeanPlayground/A36/Flags/FourBound.lean) 的严格反向不等式矛盾。

## 7. 含因子 3 时分别限制像与核

这条证明适用于 $n=3m$，允许 $3\mid m$。先对 $m$ 点环证明一个不要求函数为偶的新界。设 $D$ 个线性独立函数的空间支撑在 $R$ 内，傅里叶支撑在 $Q$ 内。若 $R$ 在每个非平凡子群的每个陪集内至多占一半，且 $m$ 为奇数，则

$$
(2m-|Q|)D\le |R||Q|.
$$

具体地，把未归一化傅里叶矩阵中属于 $Q$ 的行和属于 $R$ 的列截出，得到矩阵 $B$。矩阵 $B^*B$ 至少有 $D$ 个特征值等于 $m$，对角元均等于 $|Q|$。对 $B^*B-\frac12|Q|I$ 的平方取迹。用分圆域的伽罗瓦自同构把频率乘以任意单位，所讨论的维数仍可实现。平均后，非零位移从 $R$ 中一点出发，落回 $R$ 的比例至多为一半。由帕塞瓦尔恒等式，非对角项贡献至多 $|R||Q|(m-|Q|)/2$。整理即得上式。见 [Orbit](../LeanPlayground/A36/Flags/Orbit.lean)、[Plain](../LeanPlayground/A36/Flags/Plain.lean) 与 [SparseBound](../LeanPlayground/A36/Flags/SparseBound.lean)。

现在回到 $3m$ 点环，考察第 2 节中维数为 $a$ 的函数空间。令 $x,y$ 分别为 $S$ 在模 3 的第 0 和第 1 行中的点数。两条非中央行互为反射，故 $x+2y=|S|\le m$。令 $u,v,w$ 是频率三元组 $\{j,j+m,j+2m\}$ 中分别至少有一、二、三个点属于 $T$ 的组数。于是

$$
u\ge v\ge w,\qquad u+v+w=|T|\le m,\qquad 2a\le w+1.
$$

最后一式由第 3 节的超额计数得到，每条 $3^e$ 线中超过其容量 $2\cdot3^{e-1}$ 的点数至多是其中全满三元组的个数。

把函数限制到第 1 行，设像和核的维数分别是 $b_1,b_0$。像中的函数只会用到那 $u$ 组频率，故用上面新证的维数界。核中函数在两条非中央行都为零，第 0 行为偶函数，傅里叶变换只会用到那 $w$ 组全满频率。对偶函数使用一阶迹及柯西不等式得

$$
(2m-u)b_1\le yu,\qquad
2mb_0\le xw+\sqrt{mxw},\qquad a=b_0+b_1 .
$$

由 $2x\le m$ 和各计数约束，[RowArithmetic](../LeanPlayground/A36/Flags/RowArithmetic.lean) 给出 $m\ge385$ 时 $200a<31m$，$m\ge5005$ 时 $1000a<143m$。另一端的 $b$ 也有同样的界。根据第 2 节的超越次数下界，[multiple_three](../LeanPlayground/A36/Flags/MultipleThree.lean) 得出

$$
n\ge1155\ \Longrightarrow\ 75\varphi(n)<31n,\qquad
n\ge15015\ \Longrightarrow\ 375\varphi(n)<143n.
$$

四种或五种不同奇素因子时，按从小到大排列后用前四个或前五个奇素数逐项比较，分别与第一式或第二式矛盾。见 [Four](../LeanPlayground/A36/Flags/Four.lean) 和 [FiveShape](../LeanPlayground/A36/Flags/FiveShape.lean)。

## 8. 四方向方法和模 3 方法合用时的界

若 $n\ge5$ 时能混合，$n$ 必为奇数。若 $3\nmid n$，至少有五种不同素因子，故 $n\ge5\cdot7\cdot11\cdot13\cdot17=85085$。若 $3\mid n$，至少有六种，故 $n\ge255255$。这些界未判定任何超出覆盖范围的环一定能混合。对应的必要条件、无限族定理和有限范围完整分类见 [Results](../LeanPlayground/A36/Results.lean)。

## 9. 任意奇素数的行分解与五种素因子

[Rows](../LeanPlayground/A36/Rows/) 把第 7 节的方法推广到 $n=mp$，其中 $p=2r+1$ 为奇素数，允许 $p\mid m$。本节 $r$ 只表示非中央行的反射对数。

把空间坐标写为 $i+px$，频率坐标写为 $j+mk$。固定 $j$ 时，原变换的这 $p$ 个频率来自各行傅里叶系数的一个 $p$ 点变换，输入先各乘一个非零相因子。令 $u_i$ 为至少含 $i$ 个 $T$ 中频率的组数。若已经有 $l$ 行恒为零，根据[素数阶加法不确定性](../LeanPlayground/A36/Flags/Prime.lean)，每个剩余行的变换都只可能使用这 $u_{l+1}$ 组。详见 [Basic](../LeanPlayground/A36/Rows/Basic.lean)。

写 $s=|S|=|T|$，$x$ 为第 0 行的空间支撑大小，$a$ 为第 2 节的独立函数个数。把长度为 $p$ 的幂的频率线分为 $p$ 点小组，各组超额相加只会增大。故 [Size](../LeanPlayground/A36/Rows/Size.lean) 给出

$$
x\le m/2,\quad m\ge u_1\ge\cdots\ge u_p\ge0,\quad
\sum_{i=1}^p u_i=s\le rm,\qquad \sum_{i=r+2}^p u_i\ge2a-1.
$$

令 $f(u)=u/(2m-u)$，$C(u)=(xu+\sqrt{mxu})/(2m)$。由第 7 节的两个界，中央行至多贡献 $C(u)$ 个独立方向，空间支撑大小为 $y$ 的非中央行至多贡献 $yf(u)$ 个。对每对非中央行只需取一行，因为它消失时另一行随之消失。每次限制后，剩余维数就是该限制的核的维数。将 $r$ 个代表循环移位再平均，每个观察次序上对应的平均行大小都是 $(s-x)/(2r)$。详见 [Peel](../LeanPlayground/A36/Rows/Peel.lean)、[Order](../LeanPlayground/A36/Rows/Order.lean) 和 [Noncentral](../LeanPlayground/A36/Rows/Noncentral.lean)。

将中央行放在开头或末尾，得到[同一个维数的两个上界](../LeanPlayground/A36/Rows/Bounds.lean)

$$
\begin{aligned}
2ra&\le 2r C(u_1)+(s-x)\sum_{j=1}^r f(u_{2j}),\\
2ra&\le 2r C(u_p)+(s-x)\sum_{j=1}^r f(u_{2j-1}).
\end{aligned}
$$

相加后可用 $f$ 的凸性。若尾部 $r$ 项的和至少是 $rmt$，其中 $0\le t\le1/2$，则

$$
\sum_{i=1}^p f(u_i)\le \frac{2r-(2r+1)t}{2-t}.
$$

具体做法是在 $u_{r+1}$ 处分段，两边分别用割线给出上界。见 [Ratio](../LeanPlayground/A36/Rows/Ratio.lean) 和 [Average](../LeanPlayground/A36/Rows/Average.lean)。

[Threshold](../LeanPlayground/A36/Rows/Threshold.lean) 由此得到几个可直接使用的界。当 $p=5$ 且 $m\ge17017$ 时，单用第一种顺序即可得到 $1000a<330m$。当 $m\ge40000$ 时，$p=7$ 给出 $2000a<1120m$，而任意 $p\ge7$ 都有 $2000a<385rm$。把同样的界用于另一端，结合 $\varphi(n)\le4(a+b)$，在恰好五种不同素因子时，分别取最小素因子为 $5,7,11,13$ 或至少 $17$，与[欧拉函数的下界](../LeanPlayground/A36/Rows/Totient.lean) 逐一矛盾。最小素因子为 3 的情况已在第 7 节处理。

[no_five](../LeanPlayground/A36/Rows/Exclude.lean) 因此排除全部五素因子环长。综上，任何 $n\ge5$ 的潜在反例至少含六种不同奇素因子，故 $n\ge3\cdot5\cdot7\cdot11\cdot13\cdot17=255255$。接下来，[偶函数的二次迹界](Moment.md) 将所需素因子种数提高到 13。对至少 13 种素因子的情形，[高度向量](Levi.md) 和[三次矩计数](Cubic.md) 给出最终矛盾。
