# 用偶函数的二次迹界计数

给定空间支撑 $S$ 和频率支撑 $T$，能有多少个线性独立的偶函数同时满足这两个限制？[Moment](../LeanPlayground/A36/Moment) 的核心定理 `A36.Moment.bound` 给出一个可调的实数上界。它在 A36 证明里用到两次。

- **6 到 12 种素因子**。对[赋值构造](Flags.md)得到的两个极端支撑分别计数。每端能容纳的独立函数都少于 $\varphi(n)/8$ 个，两端相加达不到所需的 $\varphi(n)/4$。
- **至少 13 种素因子**。对同一高度函数在中位数两侧的严格尾部分别计数。这次每个不同高度都给出一个独立函数。两尾加上中位层，仍达不到投影估计要求的层数。

下文 $n>1$ 为奇数，$k=\omega(n)$ 是不同素因子的个数。环长中每个素因子的指数都可以任意大。除另有说明，Lean 定理名省略前缀 `A36.Moment.`。

## 1. 平移傅里叶核，保留偶性

写 $G=\mathbb Z/n\mathbb Z$，$U=G^\times$，$e(z)=\exp(2\pi i z/n)$。使用[不归一化傅里叶变换](../LeanPlayground/A36/ThreePrime/Fourier.lean) $Fv(j)=\sum_x v(x)e(jx)$。设 $S=-S$、$T=-T$、$|S|=|T|=an$。给定 $K$ 个线性独立的复偶函数，均满足

$$
\operatorname{supp}v\subseteq S,\qquad
\operatorname{supp}Fv\subseteq T.
$$

令 $C_T(h)=\sum_{j\in T}e(jh)$。由 $T=-T$，该数为实数，见 [Kernel](../LeanPlayground/A36/Moment/Kernel.lean) 的 `cast_coeff`。选择实数 $b$，取 $c=(1-b)n$，令

$$
L(h)=c\,1_{h=0}+b C_T(h).
$$

傅里叶反演给出 $\sum_{y\in S}L(x-y)v(y)=(c+bn)v(x)=nv(x)$。由偶性，换成 $L(x+y)$ 也得到 $nv(x)$。于是对每个 $x\in S$，将两行相加，再对满足支撑条件的偶函数空间的一组标准正交基使用贝塞尔不等式。对 $x$ 求和得到

$$
4n^2K\le\sum_{x,y\in S}\big(L(x-y)+L(x+y)\big)^2.
$$

这就是 [Bessel](../LeanPlayground/A36/Moment/Bessel.lean) 的 `bessel` 在 $c=(1-b)n$ 时的结论。偶性让两行作用在 $v$ 上的结果相同，展开平方后也多出一个反射交叉项。

记

$$
M=\sum_{x,y\in S}|C_T(x-y)|^2,\qquad
J=\sum_{x\in S}C_T(2x),\qquad
R=\sum_{x,y\in S}C_T(x+y)C_T(x-y).
$$

它们依次对应 `main`、`first`、`reflected`。[Square](../LeanPlayground/A36/Moment/Square.lean) 的 `square` 把上式展开后除以二，得到

$$
2n^2K\le |S|(c^2+2cb|T|)+b^2M+c^2+2cbJ+b^2R. \tag{1}
$$

其中独立的 $c^2$ 来自 $x=y=-y$。奇数阶只有零点可能贡献这一项，所以用 $c^2$ 作上界即可。

## 2. 单位群平均与反射误差

对 $u\in U$，令 $T_u=\{j:uj\in T\}$，即 `A36.Flags.twist u T`。[伽罗瓦共轭](../LeanPlayground/A36/Flags/Galois.lean)保证将 $T$ 换成 $T_u$ 后仍有 $K$ 个独立偶函数。对每个 $u$ 写出 (1)，再取算术平均，用上横线表示。

[Bound](../LeanPlayground/A36/Moment/Bound.lean) 将反射估计列为显式前提 `MirrorBound n`。它要求对一切模长逐点至多为 1 的 $f,g:G\to\mathbb C$ 有

$$
\left|\sum_{u\in U}\sum_{x,y,z,w\in G}
 f(x)f(y)g(z)g(w)\,e\big(u((x+y)z+(x-y)w)\big)\right|
 \le \varphi(n)n^3\prod_{p\mid n} B_p .
$$

这里和下文的素数乘积都只取不同素因子。[局部常数](../LeanPlayground/A36/Mirror/Factor.lean) 为

$$
 B_p=
 \begin{cases}
 1 & p\le7,\\
 70/100 & p=11,\\
 628/1000 & p=13,\\
 56/100 & p\ge17.
 \end{cases}
 \qquad \delta=\frac1{16}\prod_{p\mid n} B_p .
$$

对奇数阶，已证明的 [`A36.Mirror.bound`](../LeanPlayground/A36/Mirror/Bound.lean) 直接提供这个前提。若 `ho : Odd n`，Lean 中可以写 `have hmirror : A36.Moment.MirrorBound n := A36.Mirror.bound ho`。

取 $f=2\,1_S-1$、$g=2\,1_T-1$。[Center](../LeanPlayground/A36/Moment/Center.lean) 的 `center` 证明，固定 $u$ 时内层四重和恰等于

$$
16 R(S,T_{u^{-1}})-16n J(S,T_{u^{-1}})+n^2.
$$

这是因为变换后的符号函数为 $2C_T(h)-n\,1_{h=0}$，而 $\sum_y C_T(x+y)C_T(x-y)=n C_T(2x)$。取逆只会重排单位群，故 $\overline R\le n\overline J-n^2/16+n^3\delta$。这里对整个单位群求和后才取绝对值。

将这个界代入 (1)。限制 $1\le b\le4/3$，则 $c^2-b^2n^2/16\le0$，$J$ 的系数变成 $nb(2-b)$，介于零和 $n$ 之间。又因乘二是 $G$ 的置换，帕塞瓦尔恒等式和柯西不等式给出 $J\le\sqrt n\,|S|$，见 [`first_bound`](../LeanPlayground/A36/Moment/First.lean)。

因此，只要主项满足 $\overline M/n^3\le a^2-a(1-a)t$，就得到 [`bound`](../LeanPlayground/A36/Moment/Bound.lean) 的通用估计

$$
\boxed{\frac{2K}{n}\le (b-1)^2a+b(2-b)a^2-b^2a(1-a)t
       +\frac a{\sqrt n}+b^2\delta.} \tag{2}
$$

参数 $t$ 衡量主项比 $a^2$ 改善了多少。下面两种应用分别从陪集稀疏性和原始频率能量得到 $t$。

## 3. 6 到 12 种素因子时的稀疏支撑

[`A36.Flags.Band`](../LeanPlayground/A36/Flags/Extremes.lean) 要求 $S$ 在每个非平凡子群的每个陪集中至多占一半。对非零差 $h$，[`A36.Flags.orbit_of_sparse`](../LeanPlayground/A36/Flags/Orbit.lean) 因而给出 $\Pr_{u\in U}(y+uh\in S)\le1/2$。把 $M$ 的和按差分组，零差贡献 $|S|\,|T|^2$，其余差平均至多贡献 $|S|(n|T|-|T|^2)/2$。除以 $n^3$ 后得到

$$
\overline M/n^3\le a^3+\tfrac12 a^2(1-a)=a^2-a(1-a)\tfrac a2.
$$

取 $t=a/2$。式 (2) 的前三项合为 $a^2+a(1-a)\big((1-t)b^2-2b+1\big)$。选 $b=(1-t)^{-1}$ 使这部分最小。由 $0\le a\le1/2$，参数落在允许区间内。[Sparse](../LeanPlayground/A36/Moment/Sparse.lean) 的 `sparse_energy` 和 `sparse` 因此给出

$$
\frac{2K}n\le \frac{a^2}{2-a}+\frac a{\sqrt n}+\frac{\delta}{(1-a/2)^2}. \tag{3}
$$

若最小素因子为 $p$，每个 $p$ 点陪集至多有 $(p-1)/2$ 个点属于 $S$，故 $a\le(p-1)/(2p)$。式 (3) 右侧随 $a$ 和 $\delta$ 增大而增大，随 $n$ 增大而减小。

### 算术证书如何覆盖无限多个环长

[Comparison](../LeanPlayground/A36/Moment/Comparison.lean) 的 `Model.compare` 将实际素因子从小到大排列，逐项与连续奇素数比较。分六行处理最小素因子为 $3,5,7,11,13$ 及至少为 $17$ 的情形。最后一行将密度上界放宽到 $1/2$。每行分别处理 $k=6,\ldots,12$，共 42 种参数组合。

对某一组合，从该行的起始素数起取连续 $k$ 个素数 $q_j$，记 $N=\prod_j q_j$、$F=\prod_j(q_j-1)$、$W=\prod_j(1000B_{q_j})$、$Z=1000^k$。逐项比较和欧拉乘积给出

$$
n\ge N\ge250000,\qquad \frac{\varphi(n)}n\ge\frac FN,
\qquad \delta\le\frac{W}{16Z}.
$$

设密度上界为 $L/R_0$，再写 $C=2R_0-L$。用 $\sqrt n\ge500$ 后，证明式 (3) 右侧严格小于 $F/(4N)$，只需验证下列整数不等式

$$
N\big(500ZCL^2+ZC^2L+125WR_0^3\big)<125FZC^2R_0.
$$

[Certificate](../LeanPlayground/A36/Moment/Certificate.lean) 中的私有引理 `all_valid` 用 `decide +kernel` 验证全部 42 组，`Model.certificate` 再把结果转回实数。例如第一行 $k=6$ 时，$N=255255$、$F=92160$、$a\le1/3$。式 (3) 右侧至多为 $838961/9375000$，严格小于 $F/(4N)=1536/17017$。

于是每个极端支撑都有 $8K<\varphi(n)$。而 [`A36.Flags.Obstruction`](../LeanPlayground/A36/Flags/Two.lean) 要求两端合计 $4(K_1+K_2)\ge\varphi(n)$。这就证明 [`thirteen_primes`](../LeanPlayground/A36/Moment/Thirteen.lean) 的结论，即满足上述前提且已有至少六种素因子的环长，必须有至少十三种素因子。

## 4. 至少 13 种素因子时的两尾计数

取从 3 到 43 的前十三个奇素数。此后每多一种素因子，$2^k$ 翻倍，$n$ 至少翻倍，欧拉函数不会减小，反射常数的乘积也不会增大。[Large](../LeanPlayground/A36/Moment/Large.lean) 的 `large_bounds` 给出统一界

$$
n\ge 6500000000000000,\quad
\varphi(n)\ge1800000000000000,\quad
\delta\le\frac{266}{10^6},\quad
\frac{2^k}{n}\le\frac{13}{10^{13}}.
$$

这一分支还需要[三次矩论证](Cubic.md)中的高度函数 $x:G\to\mathbb R$。它是偶函数，$\sum_i x_i=0$、$\sum_i x_i^2=n$，且 $Fx$ 只支撑在单位频率 $U$ 上。对一个中位数 $m$，设

$$
h=\frac1n\sum_i |x_i-m|\ge\frac{76158}{100000}.
$$

[`A36.Cubic.Prefix`](../LeanPlayground/A36/Cubic/Flags.lean) 对 $x$ 和 $-x$ 都成立。这保证在严格上尾 $S=\{i:x_i>m\}$ 内，每个不同的高度都给出一个独立偶函数，且这些函数的频率支撑同在一个与 $S$ 等大的对称集合 $T$ 内。下尾对 $-x$ 同理。

### 原始频率为何带来改进

令 $a=|S|/n\le1/2$。由零均值和绝对值的分解得

$$
\sum_{i\in S} x_i=\tfrac n2\big(h-(1-2a)m\big)\ge anh,
$$

其中用了 $m\le h$。再由 $(76158/100000)^2\ge58/100$，并对原始频率应用柯西不等式，[Primitive](../LeanPlayground/A36/Moment/Primitive.lean) 的 `primitive_capture` 给出

$$
\frac{58}{100}a^2 n^2\le\left(\sum_{i\in S}x_i\right)^2
\le\sum_{j\in U}|C_S(j)|^2.
$$

为看清这如何控制主项，记 $P_S(d)$ 为 $S$ 内差为 $d$ 的有序对数。把差分组再对 $u$ 平均，得到

$$
\overline M=\sum_d |C_T(d)|^2\,\mathbb E_{u\in U}P_S(ud),\qquad
n\,\mathbb E_{u\in U}P_S(ud)=\sum_j |C_S(j)|^2\rho(jd).
$$

这里 $\rho(v)=\mathbb E_{u\in U}\operatorname{Re}e(uv)$。总有 $\rho(v)\le1$，且奇数阶的非零 $v$ 满足 [`A36.Ramanujan.rho_le_eighth`](../LeanPlayground/A36/Ramanujan/Bound.lean) 给出的 $\rho(v)\le1/8$。若 $d\ne0$ 且 $j$ 是单位，则 $jd\ne0$。每个非零差至少能扣去原始频率能量的 $7/8$。[后续求和](../LeanPlayground/A36/Moment/Primitive.lean) 的 `primitive_energy` 因而允许在式 (2) 中取

$$
t=\frac78\cdot\frac{58}{100}a^2.
$$

### 层数的上下界相互矛盾

[Tails](../LeanPlayground/A36/Moment/Tails.lean) 固定 $b=8/7$。式 (2) 的前三项成为 $a$ 的四次多项式 $Q(a)$，它在 $[0,1/2]$ 上的最大值是 $Q(1/2)=1047/4900$。`tail_arithmetic` 使用了下面这个非负因式分解

$$
Q(1/2)-Q(a)=\frac{1-2a}{4900}
\left(1624a^3+812a(1/2-a)+1588a+1047\right)\ge0.
$$

由 $\sqrt n\ge80000000$ 及 $\delta$ 的统一界，`tail_count` 给出上尾层数 $K_+$ 的估计

$$
\frac{2K_+}{n}\le\frac{1047}{4900}+\frac{1}{2\cdot80000000}
 +\left(\frac87\right)^2\frac{266}{10^6}\le\frac{2141}{10000}.
$$

对 $-x,-m$ 再用一次，即得相同的下尾层数界。等于中位数的位置合计至多贡献一个高度。因此全部不同高度数 $L$ 满足 $L/n\le2141/10000+1/n$。

另一方面，[`A36.Cubic.contradiction`](../LeanPlayground/A36/Cubic/Contradiction.lean) 从 [`projection_layers`](../LeanPlayground/A36/Cubic/Layers.lean) 得到 $n/4\le(7/8)L+n/16+4\cdot2^k$。合并后就会有

$$
\frac14\le\frac78\left(\frac{2141}{10000}+\frac1n\right)+\frac1{16}
 +4\frac{2^k}n<\frac14,
$$

最后的严格不等式由 `large_bounds` 直接保证。这是 [`tails`](../LeanPlayground/A36/Moment/Tails.lean) 所证的矛盾。整个计数始终使用同一个 $x$，因而能把三次矩给出的绝对偏差下界和投影给出的层数下界用在一起。
