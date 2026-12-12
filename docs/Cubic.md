# 三次矩如何限制高度层数

[主定理 `A36.Cubic.contradiction`](../LeanPlayground/A36/Cubic/Contradiction.lean) 把两种计数放在一起。投影的迹要求高度向量有足够多的不同取值。另一方面，三次矩迫使高度偏离中位数的程度足够大，进而使两侧能容纳的层数太少。这里说明两种计数之间的联系。

## 1. 输入与记号

令 $G=\mathbb Z/n\mathbb Z$，其中 $n>1$ 为奇数，$k=\omega(n)\ge 13$ 是不同素因子的个数。记 $U=G^\times$。傅里叶变换沿用 [`ThreePrime.transform`](../LeanPlayground/A36/ThreePrime/Fourier.lean) 的正号约定，

$$
(Fv)_j=\sum_{i\in G}v_i\chi(ji),\qquad \chi(t)=\exp(2\pi\mathrm i t/n).
$$

实高度向量 $x$ 满足 $x_{-i}=x_i$、$\sum_i x_i=0$、$\sum_i x_i^2=n$。复正交单位向量组 $a_1,\ldots,a_r$ 满足 $4r\ge\varphi(n)$。向量 $x$ 和所有 $a_\ell$ 的傅里叶支撑都包含在 $U$ 中。若 $x_i=x_j$，则每个 $a_\ell$ 在 $i,j$ 上取值相同。

记 $P$ 为这组向量张成空间的 Hermitian 正交投影矩阵的实部，置

$$
P_{ij}=\operatorname{Re}\sum_\ell a_\ell(i)\overline{a_\ell(j)},\qquad
K_{ij}=P_{ii}+P_{jj}-2P_{ij}
=\sum_\ell |a_\ell(i)-a_\ell(j)|^2.
$$

最后一个等式是 [`projection_dist`](../LeanPlayground/A36/Cubic/Projection.lean)。三次矩记为 $D_3=n^{-2}\sum_{i,j}|x_i-x_j|^3$。[对数高度的变分论证](Levi.md) 同时给出等高条件和下面的三次矩不等式。

$$
D_3\le \frac{2}{rn}\sum_{i,j}|x_i-x_j|K_{ij}+10^{-6}. \tag{1}
$$

此外还需下面介绍的两个傅里叶旗标，以及最后一步使用的 `Moment.MirrorBound n`。下文未写命名空间的 Lean 声明均在 `A36.Cubic` 内。

## 2. 阈值截取与傅里叶旗标

[`Prefix x`](../LeanPlayground/A36/Cubic/Flags.lean) 对每一个严格上前缀 $S=\{i:x_i>c\}$ 给出一个与之等势且关于取负对称的频率集合 $T$。若 $L_S=|x(S)|$，则存在 $L_S$ 个线性独立的复偶函数，支撑在 $S$ 中，傅里叶支撑在 $T$ 中。对 $-x$ 使用同一定义即可处理严格下前缀。

说明这种性质如何从极限获得。设各项非零的偶向量 $z^{(s)}$ 满足

$$
(Fz^{(s)})_j\big(F((z^{(s)})^{-1})\big)_{-j}=n,
\qquad
\frac{\log|z_i^{(s)}|}{R_s}\longrightarrow x_i,
\qquad R_s\longrightarrow +\infty,
$$

其中逆为逐项倒数。`ratio_zero` 说明窗口外的坐标除以窗口内的任一坐标都趋于零。由傅里叶配对，对任意测试向量 $v$ 还有

$$
\sum_i\frac{v_i}{z_i^{(s)}}=\sum_j\frac{(Fv)_j}{(Fz^{(s)})_j}.
$$

[`sequence_cuts`](../LeanPlayground/A36/Cubic/Cut.lean) 固定一个细化尾滤子的超滤子。在复数列空间中，把相对 $S$ 内每个坐标都趋于零的数列组成子空间，沿它投影到一个代数补空间。这个投影与有限傅里叶求和交换。对投影后保留下来的数列，投影值与原值之比趋于 1，其余数列投影为零。用投影后的空间坐标作测试向量，在配对等式两侧取极限，得到 $|S|=|T|$。同一个超滤子保证 $S$ 增大时 $T$ 也按包含关系增大。

`upper_prefix` 对每个 $b\in x(S)$ 再截取 $\{i:x_i\ge b\}$。按高度排序，每次新增一层都能选到一个先前各向量为零而新向量非零的坐标，因此得到线性独立性。`flags` 再对逐项倒数做一次，给出两个方向的旗标。

用 [`Flags.even_bound`](../LeanPlayground/A36/Flags/EvenBound.lean) 估计这些偶函数所张成空间的维数，[`Prefix.count` 和 `Outer.count`](../LeanPlayground/A36/Cubic/Diagonal.lean) 得到上下两侧通用的层数界

$$
2nL_S\le |S|^2+\sqrt n\,|S|. \tag{2}
$$

## 3. 投影的对角和与 Ramanujan 核

[`Projection.lean`](../LeanPlayground/A36/Cubic/Projection.lean) 证明 $P$ 对称、行和为零且迹为 $r$。行和为零来自频率零不属于 $U$。对任意 $B\subseteq G$，用集合指示函数作 Bessel 不等式的测试向量，`projection_square` 和 `projection_cap` 给出

$$
Q_B:=\sum_{i,j\in B}P_{ij}
=\sum_\ell\left|\sum_{i\in B}a_\ell(i)\right|^2\le |B|.
$$

利用原始频率支撑还能改进这个界。令 $d$ 为 $t$ 的加法阶，定义

$$
\rho(t)=\frac1{\varphi(n)}\sum_{u\in U}\operatorname{Re}\chi(ut)
=\frac{\mu(d)}{\varphi(d)}.
$$

[`Ramanujan.rho_eq`](../LeanPlayground/A36/Ramanujan/Basic.lean) 按加法阶划分单位群作用的轨道，对各子群上的特征和作 Möbius 反演。测试向量 $v_i=\varphi(n)\sum_{j\in B}\rho(i-j)$ 本身只含原始频率，且对任何具有该支撑的 $f$ 都有 $\langle v,f\rangle=n\sum_{i\in B}f_i$。取 $f=v$ 求出范数，再用 Bessel 不等式，`projection_primitive` 得到

$$
nQ_B\le\varphi(n)\sum_{i,j\in B}\rho(i-j).
$$

若 $B$ 是非空等高层，则各 $a_\ell$ 在 $B$ 上恒定，故 $Q_B=|B|\sum_{i\in B}P_{ii}$。问题于是化为对 $\rho$ 逐行求和。

当 $t\ne 0$ 时，正的 Möbius 值要求 $d$ 至少含两个不同奇素因子，因而 $\rho(t)\le 1/8$，见 [`Ramanujan.rho_le_eighth`](../LeanPlayground/A36/Ramanujan/Bound.lean)。为利用 $B=-B$，把列 $j,-j$ 配对。若两项均非零，$i-j$ 与 $i+j$ 的阶都平方自由，两阶的最小公倍数消去 $2i$，也就消去 $i$。比较各素因子的欧拉函数因子，得到

$$
|\rho(i-j)\rho(i+j)|\le |\rho(i)|.
$$

若 $j\ne i$ 且 $j\ne-i$，由 $(1/8-\rho(i-j))(1/8-\rho(i+j))\ge 0$ 得到两项和至多 $1/8+8|\rho(i)|$。补入 $j=\pm i$ 的贡献后，[`Ramanujan.rho_row` 与 `Ramanujan.rho_row_uniform`](../LeanPlayground/A36/Ramanujan/Pair.lean) 分别给出

$$
\sum_{j\in B}\rho(i-j)\le
\frac78+\frac{|B|}{16}+4|B|\,|\rho(i)|,
\qquad
\sum_{j\in B}\rho(i-j)\le\frac78+\frac{|B|}{8}.
$$

[`Layers.lean`](../LeanPlayground/A36/Cubic/Layers.lean) 的 `rowError` 取 $d_i=\min(1/4,16|\rho(i)|)$。每个平方自由的阶对 $\sum_i|\rho(i)|$ 贡献 1，所以 `Ramanujan.sum_abs_rho` 给出总和 $2^k$。于是

$$
\sum_i d_i\le16\cdot2^k,\qquad
\sum_i d_i^2\le\tfrac14\sum_i d_i\le4\cdot2^k.
$$

按高度划分反射对称的集合 $A$，记 $L_A=|x(A)|$、$H_A=\sum_{i\in A}P_{ii}$。`projection_layer` 和 `projection_partition` 把上述估计相加，得到

$$
nH_A\le\varphi(n)\left(\frac78L_A+\frac{|A|}{16}+\frac14\sum_{i\in A}d_i\right).
$$

对上、下前缀，代入 (2) 和 $\varphi(n)\le4r$。令 $s=|A|/n$，`projection_prefix` 得到

$$
\frac nr H_A\le\left(\frac14+\frac74s+\frac7{4\sqrt n}\right)|A|+\sum_{i\in A}d_i. \tag{3}
$$

对全集则利用 $H_G=r$，由 `projection_layers` 得到所需的全局层数下界

$$
\frac n4\le\frac78 L_G+\frac n{16}+4\cdot 2^k. \tag{4}
$$

## 4. 用中位数和有限余面积公式估计上界

`exists_median` 取使闭下侧至少占一半的最小样本值 $m$，于是严格上下侧均至多占一半。令 $h=n^{-1}\sum_i|x_i-m|$。[`median`](../LeanPlayground/A36/Cubic/Median.lean) 利用中心化、单位均方和中位数最小化绝对偏差，证明

$$
|m|\le h,\qquad 0<h\le1,\qquad \sum_i(x_i-m)^2\le2n.
$$

记 $E_K(y)=\sum_{i,j}|y_i-y_j|K_{ij}$。[`Outer`](../LeanPlayground/A36/Cubic/Coarea.lean) 表示 $A=\{i:x_i>t\}$ 且 $t\ge m$，或 $A=\{i:x_i<t\}$ 且 $t\le m$。由 $P$ 的行和与迹，[`Upper.lean`](../LeanPlayground/A36/Cubic/Upper.lean) 算出

$$
E_K(1_A)=2\big((n-2|A|)H_A+|A|r+2Q_A\big).
$$

此时 $s\le 1/2$，故可代入 (3) 以及 $Q_A\le |A|$。常数 $305/224$ 来自下列二次式在 $s=5/28$ 处的最大值，

$$
1+(1-2s)(1/4+7s/4)=5/4+5s/4-7s^2/2\le305/224.
$$

置 $\alpha=305/224+7/(4\sqrt n)+2/r$，则 $E_K(1_A)\le 2r\sum_{i\in A}(\alpha+d_i)$。`coarea` 将 $x-m$ 的正、负部分分别按不同取值逐层分解，把指示函数估计相加，得到 $E_K(x)\le2r\sum_i(\alpha+d_i)|x_i-m|$。对误差用 Cauchy–Schwarz，再代入 (1)，`upper` 给出

$$
D_3\le 4\left[\left(\frac{305}{224}+\frac7{4\sqrt n}+\frac2r\right)h
+\sqrt{\frac{8\cdot2^k}{n}}\right]+10^{-6}. \tag{5}
$$

## 5. 用三点分布估计下界

[`kernel`](../LeanPlayground/A36/Cubic/Kernel.lean) 证明，对总质量和一阶矩都为零的实权重 $w_i$，有 $\sum_{i,j}w_iw_j|x_i-x_j|^3\ge0$。关键等式为

$$
(u-v)_+^3=6\int (u-t)_+(t-v)_+\,dt.
$$

积分区间只需覆盖所有样本值。加权后，两个一次正部的和因零质量与零一阶矩而相等，乘积便是平方。交换方向再相加得到绝对值三次方。将此结论用于两个同质量、同均值分布的差，得到 `compare_energy`。

令 $X$ 在各个 $x_i$ 上按样本等概率取值，$b=1/h$。[`Lower.lean`](../LeanPlayground/A36/Cubic/Lower.lean) 取比较变量 $Z$，在 $b,-b,m$ 处依次赋质量 $p,q,1-p-q$。当 $h<1$ 时

$$
p=\frac{h-m}{2(b-m)},\qquad q=\frac{h+m}{2(b+m)}.
$$

当 $h=1$ 时直接取 $p=q=1/2$。两种情况下 $0\le p,q\le1/2$，且 $Z$ 与 $X$ 有相同的均值与二阶矩，并满足 $\mathbb E|Z-m|=h$。势函数 $V(t)=\mathbb E|t-Z|^3$ 满足

$$
V(t)\ge b+(2b+h)t^2+(1-b^2)|t-m|.
$$

在 $t\ge m$ 的半轴上，两边之差是 $(1-2p)(t-m)(t-b)^2+2p(t-b)_+^3$。另一半由反射得到。三处支撑点上均取等号，所以 $\mathbb E V(X)\ge 2(h+b)=\mathbb E V(Z)$。`compare_energy` 给出 $2\mathbb E V(X)\le D_3+\mathbb E V(Z)$，于是 `lower` 证明

$$
D_3\ge 2(h+1/h). \tag{6}
$$

## 6. 由绝对偏差得到矛盾

[`Moment.large_bounds`](../LeanPlayground/A36/Moment/Large.lean) 在 $k\ge13$ 时给出

$$
n\ge6500000000000000,\qquad 4r\ge\varphi(n)\ge1800000000000000,
\qquad 2^k/n\le13/10^{13}.
$$

因此 (5) 中的 $7/(4\sqrt n)$、$2/r$ 和平方根项分别都至多 $10^{-5}$。合并 (5) 与 (6) 后得到

$$
\frac2h\le\left(4\cdot\frac{305}{224}+8\cdot10^{-5}-2\right)h+41\cdot10^{-6}.
$$

左侧随 $h>0$ 递减，右侧递增，而在 $h=76158/100000$ 时左侧仍严格大于右侧。这一步在 [`Contradiction.lean`](../LeanPlayground/A36/Cubic/Contradiction.lean) 中用有理数不等式验证。

所以 $\sum_i|x_i-m|\ge n\cdot76158/100000$。将此结论与 (4)、两个傅里叶旗标和反射项估计一起交给 [`Moment.tails`](../LeanPlayground/A36/Moment/Tails.lean)，即得矛盾。
