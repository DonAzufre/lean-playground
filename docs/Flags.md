# 从独立相位到三个素因子的全时刻排除

[主定理](../LeanPlayground/A36/Results.lean) `cycleGraph_noMixing_three_factors` 证明，对任意 $n\\ge 5$，只要 $n$ 是偶数或至多有三种不同的素因子，就没有实数时刻能使环图从任一起点精确均匀混合。各素因子的指数没有上限。

下面集中讲奇数且至少有两种素因子的情形。偶数和素数幂见[基础导读](A36.md)。假设时刻 $t$ 均匀混合，令 $z_j=\\exp(it\\lambda_j)$，傅里叶变换 $F$ 不归一化。时刻零已排除，且此时 $4\\mid\\varphi(n)$、$\\varphi(n)\\ge8$。[超越次数下界](HalfRank.md) 保证 $z$ 中至少能选出 $r=\\varphi(n)/4$ 个代数独立的坐标。下文也允许 $r$ 更大。

## 1. 让很多独立坐标同时到达极值

将 $z$ 和逐项倒数 $z^{-1}$ 拼成一个向量 $x$。取在所有坐标上超越的辅助数 $u$，构造分次代数

$$
A=\\mathbb Q[u,ux_1,\\ldots,ux_{2n}].
$$

$u$ 在 $A$ 中不可逆，且 $A$ 的超越次数至少为 $r+1$。在 $u=0$ 的纤维上可以找到一个素理想 $P$，使 $A/P$ 仍有至少 $r$ 个代数独立的坐标。这里使用诺特正规化、主理想定理与素理想的下降性质。见 [Cone](../LeanPlayground/A36/Flags/Cone.lean)、[Fiber](../LeanPlayground/A36/Flags/Fiber.lean)。

取支配 $A_P$ 的赋值环 $V$。采用乘法记号，环内元素的值至多为 1。令 $M=|u|_V^{-1}>1$，每个 $|x_i|_V\\le M$。在剩余域中，$u$ 消失，因而那 $r$ 个独立坐标只能来自 $ux_i$，对应的 $|x_i|_V$ 都恰好为 $M$。

再在剩余域上取赋值，利用独立坐标上单项式的字典序区分这些坐标。提升后得到更细的赋值环 $W\\subseteq V$，保留所有原来的严格不等式，又在这个共同极值上区分出至少 $r$ 个不同的值。两次剩余特征均为零。见 [Residue](../LeanPlayground/A36/Flags/Residue.lean)、[Refinement](../LeanPlayground/A36/Flags/Refinement.lean)、[Infinity](../LeanPlayground/A36/Flags/Infinity.lean)。

## 2. 两端合计至少有 $r$ 个独立偶函数

设 $S$ 是 $z$ 中粗赋值为 $M$ 的位置，$T$ 是 $Fz$ 中粗赋值至少为 $M$ 的位置。在时间 $-t$ 对 $z^{-1}$ 同样定义 $U,Y$。记 $a,b$ 为 $S,U$ 内各自的细赋值层数。

- $a+b\\ge r$。由于 $(Fz)_j(F(z^{-1}))_j=n$ 且 $|n|_V=1$，有 $T\\cap Y=\\varnothing$。
- 任取 $p\\mid n$ 为奇素数。每一条步长 $n/p$ 的 $p$ 点线上，相位乘积为 1，所有粗赋值都在 $[1/M,M]$ 内。故 $S$ 和 $U$ 各自在线上至多占 $(p-1)/2$ 个位置。
- $|S|=|T|$，且存在 $a$ 个线性独立的复偶函数，其支撑在 $S$ 内、傅里叶支撑在 $T$ 内。对 $U,Y,b$ 同理。

最后一点用到[阈值截取](../LeanPlayground/A36/Cuts.lean)。将有限多个值按细赋值排序，在每一个不同层的下方截取一次。截取所得向量的非零位置恰为门槛上方的位置，变换后也有同样的性质，两侧非零项数相等。每次降低门槛都会新增一个原来为零的坐标，从而给出三角形的线性独立性证明。见 [Cumulative](../LeanPlayground/A36/Flags/Cumulative.lean)、[Extremes](../LeanPlayground/A36/Flags/Extremes.lean)。以上结论合在 [Obstruction](../LeanPlayground/A36/Flags/Two.lean) 中。

## 3. 单个素数方向能容纳多少个独立函数

令 $k=dp$ 是整除 $n$ 的最大 $p$ 次幂，$n=mk$。在互素坐标 $\\mathbb Z_m\\times\\mathbb Z_k$ 中，固定第一坐标 $j$，记 $T$ 在这条线上的点数为 $t_j$。置

$$
\\alpha_p=\\frac{p-1}{2p},\\qquad B=(1-\\alpha_p)k,\\qquad
E_k(T)=\\sum_j\\max(0,t_j-B).
$$

若全部 $t_j\\le B$，符合支撑条件的函数只能为零。为看清原因，先将函数整体缩放，在剩余特征 $p$ 下保留至少一个非零项。部分傅里叶多项式在约化前有至少 $k-B=d(p-1)/2$ 个不同的根，这些根约化后都变成 1。因为 $(X-1)^d=X^d-1$，沿 $m$ 方向反演后，按指数模 $d$ 分组的每个小多项式都在 1 处有至少 $(p-1)/2$ 重的零点。每个小多项式的次数小于 $p$，非零项数却至多为 $(p-1)/2$，由稀疏多项式的重数界只能全为零，矛盾。见 [Collapse](../LeanPlayground/A36/Flags/Collapse.lean)。

一般情形下，每条线只需观测超出 $B$ 的那些频率。若这些观测值全为零，就回到上一段，所以观测是单射。偶性允许在 $j,-j$ 两条线上只观测一侧，中央线最多多付一个计数单位。于是

$$
2a\\le E_k(T)+[t_0>B],\\qquad
2(a+b)\\le E_k(T)+E_k(Y)+1.
$$

第二式利用了 $T,Y$ 不相交，中央线无法同时超额。见 [Trim](../LeanPlayground/A36/Flags/Trim.lean)、[Dimension](../LeanPlayground/A36/Flags/Dimension.lean)、[Capacity](../LeanPlayground/A36/Flags/Capacity.lean)。

由 $E_k(T)\\le\\alpha_p|T|\\le n\\alpha_p^2$ 及 $Y$ 的同一估计，推出

$$
\\frac{\\varphi(n)}n\\le (1-1/p)^2.
$$

否则两个整数超额都至多为 $\\varphi(n)/4-1$，与 $4(a+b)\\ge\\varphi(n)$ 矛盾。若 $n=p^i q^j$、$p<q$ 且 $i,j>0$，则 $\\varphi(n)/n=(1-1/p)(1-1/q)$ 严格超过右侧。这样就排除了全部两素因子情形。见 [no_two](../LeanPlayground/A36/Flags/Two.lean)。

## 4. 三个方向不能同时达到各自的上界

若 $n=A B C$，其中 $A,B,C$ 分别为 $p<q<\\ell$ 的正整数次幂，令 $H_k(T)=\\sum_j t_j^2/k$，此处 $k$ 依次取 $A,B,C$。对 $0\\le x\\le1$ 有 $(x-1+\\alpha_p)_+\\le\\alpha_p x^2$。代入 $x=t_j/k$，在 $p$ 方向得到

$$
(2(a+b)-1)/\\alpha_p\\le H_A(T)+H_A(Y).
$$

另两个方向也成立。另一方面，$H_A(T)$ 是沿 $A$ 方向平均后的指示函数的平方范数。在傅里叶域，平均只保留频率为 $A$ 的倍数的项。三个方向相加，只有零频出现三次，其余频率至多出现两次。由帕塞瓦尔恒等式得到

$$
H_A(T)+H_B(T)+H_C(T)\\le 2|T|+|T|^2/n.
$$

见 [Pair](../LeanPlayground/A36/Flags/Pair.lean) 与 [EfronStein](../LeanPlayground/A36/Flags/EfronStein.lean)。将两端的估计相加，并用 $|T|,|Y|\\le n\\alpha_p$，得到必要条件

$$
(\\varphi(n)/2-1)(1/\\alpha_p+1/\\alpha_q+1/\\alpha_\\ell)
\\le 2n\\alpha_p(2+\\alpha_p).
$$

但 $p\\ge3$、$q\\ge p+2$、$\\ell\\ge q+2$ 使左边严格大于右边。具体地，令 $X=1-1/p$，类似定义 $Y',Z$ 对应 $q,\\ell$。由 $Y'\\ge X+(1-X)^2$ 和 $Z\\ge X+3(1-X)^2/2$ 配方得 $XY'+XZ+Y'Z\\ge X(2+X/2)+1/8$。乘以 $n\\ge105$ 后，多出的 $n/8$ 超过三项倒数之和的上界 9。见 [TripleBound](../LeanPlayground/A36/Flags/TripleBound.lean) 与 [no_three](../LeanPlayground/A36/Flags/Three.lean)。

## 5. 一般问题的边界

因此任何 $n\\ge5$ 的反例都必须是至少有四种素因子的奇数，故 $n\\ge3\\cdot5\\cdot7\\cdot11=1155$。这一推论来自[素因子分解](../LeanPlayground/A36/Flags/ThreeShape.lean)，无需逐个枚举。结合 3 和 4 点环的显式时刻，即得 `cycleGraph_mixing_iff_of_lt_1155`。四种或更多素因子时，上述三方向严格不等式的证明不再适用，尚需进一步限制两端的独立函数空间。
