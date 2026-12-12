# 相位域的超越次数

设 $z_j=\exp(it\lambda_j)$，其中 $\lambda_j=2\cos(2\pi j/n)$。用 $r$ 表示 $\mathbb Q(z_0,\ldots,z_{n-1})$ 在 $\mathbb Q$ 上的超越次数，即能从相位中选出的代数独立元素的最大个数。

[rank_interval_of_mixing](../LeanPlayground/A36/Results.lean) 证明，若 $n\ge5$ 且某个实数时刻均匀混合，则

$$
\varphi(n)\le 4r<n.
$$

右侧由[相位的域导子](A36.md#8-奇数环上独立相位的数目)给出。左侧来自一个与均匀混合无关的定理。只要 $\varphi(n)\ge8$ 且 $t\ne0$，[phase_lower](../LeanPlayground/A36/HalfRank/Lower.lean) 就给出 $r\ge\lfloor\varphi(n)/4\rfloor$。潜在反例的环长为含至少两个不同素因子的奇数，此时 $4\mid\varphi(n)$。两个界单独使用仍有重叠，例如 $n=77$ 时给出 $15\le r\le19$。[同时考察两端的赋值层](Flags.md) 则能排除这个例子以及所有至多含三种素因子的环长。

## 1. 从环上的谱到格点

取 $a=\lambda_1$，记其最小多项式次数为 $d$。令 $\zeta$ 为相应的本原单位根。因为 $\zeta^2=a\zeta-1$，它的所有非负整数次幂都在 $a^i,\zeta a^i$（$0\le i<d$）的有理张成空间内。所以 $\varphi(n)\le2d$。

令 $\alpha_i=2a^i$。这组实数在有理数域上线性无关。因为 $a$ 是代数整数，有整数乘法表 $\alpha_i\alpha_j=\sum_k T_{ijk}\alpha_k$。由 $a\lambda_j=\lambda_{j-1}+\lambda_{j+1}$ 和 $\lambda_0=2$，各 $\alpha_i$ 都是特征值的整数线性组合，故 $\exp(it\alpha_i)$ 属于相位域。见 [Spectrum.lean](../LeanPlayground/A36/HalfRank/Spectrum.lean)。

下面只使用线性无关、整数乘法表和 $d\ge4$。令 $x$ 列出 $\exp(it\alpha_i)$ 及其逆，共 $m=2d$ 个数。假设它们都在 $\mathbb Q(\theta_1,\ldots,\theta_r)$ 上代数。目标是证明 $d<2(r+1)$，从而 $r\ge\lfloor d/2\rfloor$。

## 2. 在固定高度上至多有多少个值

[Denominator.lean](../LeanPlayground/A36/HalfRank/Denominator.lean) 选取一个有限扩张的基 $e_k$，把 $1$、各个 $x_i$ 及各个 $e_i e_j$ 的基坐标写成以同一个 $D(\theta)\ne0$ 为分母的整系数多项式之商。由此构造递增的有限集合 $B(h)$。

- $B(1)$ 包含 $0,1,-1$ 和各 $x_i$。
- 两数相乘时高度相加。至多 $2^j$ 个高度为 $h$ 的数相加，高度至多为 $h+j$。
- 对 $h\ge1$，每个值都能写成 $\sum_k e_k P_k(\theta)/D(\theta)^{2h-1}$，其中 $P_k$ 的次数和系数的二进制位数都是 $O(h)$。

分母指数中的 $-1$ 给乘法表留出一次分母。分子的系数绝对值之和在乘法下次乘，求和则至多多用 $j$ 比特。固定 $h$ 时每个分子至多有 $O(h^r)$ 个系数位置，因此

$$
\log |B(h)|=O(h^{r+1}).
$$

见 [Growth.lean](../LeanPlayground/A36/HalfRank/Growth.lean) 和 [Counting.lean](../LeanPlayground/A36/HalfRank/Counting.lean)。这里计数的是不同取值，同一个值有多种表示也只算一次。

## 3. 每个大尺度都存在模长受控的小值

[small_values](../LeanPlayground/A36/HalfRank/SmallValues.lean) 证明存在固定的正数 $J,c,C$，使每个充分大的正整数 $N$ 都满足

$$
\exists y\in B(JN^2),\qquad e^{-2CV}\le |y|\le e^{-cV},
\qquad V=N^d\log N.
$$

这里取 $c=1/2$。以下在固定的大尺度上反设这个区间没有取值。

### 格点与指数和

以 $G_L$ 表示 $\sum_i u_i\alpha_i$ 中各 $u_i$ 取 $0,\ldots,L-1$ 的格点集。格点大小为 $O(L)$，间距至少为常数乘 $L^{1-d}$。后者来自非零格点的乘法矩阵，其行列式为非零整数，余子式为 $O(L^{d-1})$。同时 $\nu\in G_{AN},s\in G_{SN}$ 时，$e^{it\nu s}$ 是 $x$ 的单项式，各指数至多为常数乘 $ASN^2$。见 [Lattice.lean](../LeanPlayground/A36/HalfRank/Lattice.lean) 和 [Grids.lean](../LeanPlayground/A36/HalfRank/Grids.lean)。

### 为小网格上的取值编码

记 $X_H$ 为在 $x$ 处求值的非负整系数多项式集合，各变量次数小于 $H$，系数小于 $2^H$。取 $H$ 为固定常数乘 $AN^2$，足以容纳 $s\in G_N$ 时上述单项式的所有指数。

在 $X_H$ 中选取一个极大子集，各点距离严格大于 $e^{-cV}$。记其大小为 $M$。因为 $0,1\in X_H$，可保证 $M\ge2$。由极大性，每个值都与某个代表距离至多 $e^{-cV}$。两数之差属于 $B(JN^2)$，故距离实际小于 $e^{-2CV}$。

对每个 $\nu\in G_{AN}$ 独立选一个代表 $a_\nu$。小网格上 $\sum_\nu a_\nu e^{it\nu s}$ 属于 $X_{3H}$。把指数按 $H$ 分段，系数按 $2^H$ 拆成三位，可将 $X_{3H}$ 中每个元素写为 $D_0=3^{m+1}$ 个 $X_H$ 元素的固定线性组合，乘数的模至多为 $2^{2H}$。每个小网格点只需记录 $D_0$ 个代表就可将误差控制在 $D_0 2^{2H} e^{-2CV}$。

先选 $A$ 使 $A^d>D_0$。所有选法有 $M^{(AN)^d}$ 种，记录至多有 $M^{D_0 N^d}$ 种。两个不同选法的记录相同，取其差为 $b_\nu$。于是整函数

$$
f(z)=\sum_{\nu\in G_{AN}} b_\nu e^{\nu z}
$$

在所有 $itG_N$ 上都满足 $|f|\le e^{-CV}$，但至少有一项 $|b_\nu|>e^{-cV}$。见 [Doubling.lean](../LeanPlayground/A36/HalfRank/Doubling.lean)、[Shift.lean](../LeanPlayground/A36/HalfRank/Shift.lean) 和 [Packing.lean](../LeanPlayground/A36/HalfRank/Packing.lean)。

### 两次外推与系数反演

选定 $S$ 使 $S^d/2\ge (2d+2)A^d+1$，取 $C=(3d+4)S^d$。最后令 $J$ 足够大，使前面的差和大网格 $itG_{SN}$ 上的函数值都属于 $B(JN^2)$。这只需要 [Budget.lean](../LeanPlayground/A36/HalfRank/Budget.lean) 中的乘法与求和规则。

在半径 $N^{d-1}$ 的圆周上有 $|f|\le e^{O(N^d)}$。逐个取解析差商 $(f(z)-f(w))/(z-w)$，每步删去一个节点，用最大模原理和节点间距控制误差。[Schwarz.lean](../LeanPlayground/A36/HalfRank/Schwarz.lean) 先把小网格上的界传播到包含大网格的圆盘，得到 $|f|\le e^{-V/2}$。由反设，大网格点上必有 $|f|<e^{-2CV}$。第二次外推得到单位圆盘上 $|f|\le e^{-S^d V/2}$。

依次使用算子 $\partial_z-\mu$ 消去目标频率以外的所有项，每次应用一阶柯西估计。由频率间距，[Vandermonde.lean](../LeanPlayground/A36/HalfRank/Vandermonde.lean) 把反演放大倍数控制在 $e^{(2d+2)A^d V}$ 以内。因此每一项 $|b_\nu|\le e^{-V}$，与构造矛盾。[Propagation.lean](../LeanPlayground/A36/HalfRank/Propagation.lean) 完成两次外推与反演的衔接。

## 4. 用各尺度的小值构造足够多的不同取值

取 $N=2^j$，将相应的小值记作 $y_j$，令 $s_j=-\log|y_j|$。从某个固定的 $j_0$ 起，$s_j$ 在 $j2^{dj}$ 的两个正常数倍之间，故相邻比值有统一上界。

给定 $0\le u\le s_k$，依次以 $s_k,\ldots,s_{j_0}$ 为除数，取整数商并保留余数。各商 $a_j$ 一致有界，最终余数小于 $s_{j_0}$。于是乘积 $\prod_j y_j^{a_j}$ 的负对数模长与 $u$ 相差不到 $s_{j_0}$，其高度为 $O(4^k)$。

以足够大的固定步长选取 $u$，就能构造常数乘 $k2^{dk}$ 个值，使相邻模长之比小于 $1/3$。这些数的全部子集和两两不同，因为首次出现分歧的那一项的模大于后续各项模之和。求和只需增加 $O(k)$ 的高度。与第 2 节比较得

$$
k2^{dk}\ll \log |B(O(4^k))|\ll 2^{2k(r+1)}.
$$

若 $d\ge2(r+1)$，左端多出的 $k$ 使此式无法一直成立。见 [Digits.lean](../LeanPlayground/A36/HalfRank/Digits.lean) 和 [lattice_lower](../LeanPlayground/A36/HalfRank/Lower.lean)。这个下界不使用任何额外的代数独立性猜想。
