# 从代数独立相位到高度向量和等高约束

假设一个奇数阶环在某时刻精确均匀混合。相位向量记为 $z$，从中选出 $r$ 个代数独立坐标。[超越次数估计](HalfRank.md) 已保证所需的 $4r\ge\varphi(n)$。当 $n$ 有至少 13 种不同素因子时，[Levi.exclude](../LeanPlayground/A36/Levi/Exclude.lean) 用以下构造导出矛盾。本篇说明构造本身，后续计数见[三次矩导读](Cubic.md)。

## 1. 为什么需要同一个高度向量

令 $G=\mathbb Z/n\mathbb Z$，$F$ 为未归一化的正号傅里叶变换。要找到实向量 $w$ 和 $r$ 个复正交单位向量 $a_1,\ldots,a_r$，满足以下条件。

- $w$ 的和为零，$\sum_i w_i^2=n$。它和每个 $a_\ell$ 都是偶函数，傅里叶支撑只含模 $n$ 的单位。
- 每个严格上、下截集都有[傅里叶旗标](Cubic.md#2-阈值截取与傅里叶旗标)，每个高度层贡献一个线性独立方向。
- 每当 $w_i=w_j$，所有 $\ell$ 都满足 $a_\ell(i)=a_\ell(j)$。
- 写 $K_{ij}=\sum_\ell|a_\ell(i)-a_\ell(j)|^2$，则

$$
\frac1{n^2}\sum_{i,j}|w_i-w_j|^3
\le \frac2{rn}\sum_{i,j}|w_i-w_j|K_{ij}+10^{-6}. \tag{1}
$$

等高约束让我们能用 $r$ 控制不同高度的个数。式 (1) 控制这些高度离中位数有多远。把两项估计用于同一组高度，才可以在最后比较上、下界。

## 2. 保留代数关系，允许相位离开单位圆

取 $K=\overline{\mathbb Q}\cap\mathbb C$，令 $I$ 为在 $z$ 处取零的所有 $K$ 系数多项式组成的理想，$X$ 为它们在 $\mathbb C^G$ 的公共零点集。原相位 $z$ 是 $X$ 中的一个点。在 $X$ 上变化时不再假设坐标模长为 1。

[torus](../LeanPlayground/A36/Levi/Torus.lean) 证明任意 $y\in X$ 都满足

$$
y_i=y_{-i},\qquad \prod_{i\in C}y_i=1,\qquad
(Fy)_j\,(F(y^{-1}))_{-j}=n.
$$

$C$ 遍历非平凡子群的陪集，逆取逐项倒数。取 $C=G$ 可知各坐标非零，且 $y_i^{-1}=\prod_{k\ne i}y_k$。因此最后一个等式可以写成多项式关系，里面的单位根也属于 $K$。对陪集乘积取模再取对数，或者沿曲线对乘积求导，得到两个在各陪集上和为零的向量

$$
Y_i(y)=\log|y_i|,\qquad a_i=\dot y_i/y_i.
$$

每个非单位频率的特征在某个非平凡子群上恒为 1，故这两个向量在该频率的傅里叶系数均为零。见 [Primitive.lean](../LeanPlayground/A36/Levi/Primitive.lean)。

### 可积分的切方向

设选中的下标为 $s(1),\ldots,s(r)$。[fields](../LeanPlayground/A36/Levi/Fields.lean) 构造 $r$ 个多项式向量场 $V_\ell$ 和一个多项式 $D$，满足

$$
D(z)\ne0,\quad V_{\ell,s(k)}(z)=\mathbf 1_{\ell=k}D(z),\quad
\sum_j V_{\ell,j}\,\partial_j P\in I\quad(P\in I).
$$

先用域导子在代数独立坐标上指定标准基。由链式法则，结果满足所有线性化的代数关系。对复数域作 $K(z)$ 线性投影，保持 $K(z)$ 上的恒等映射，再统一清分母，即得所述向量场。这些场在 $X$ 上的同一子矩阵仍等于 $D(y)$ 乘单位矩阵，因为每项差都属于 $I$。

任取复系数 $c_\ell$，令 $V=\sum_\ell c_\ell V_\ell$。在 $X$ 上任一点出发，解实时间方程 $\gamma'=V(\gamma)$。对 $I$ 选有限个生成元 $P_j$ 后，向量 $(P_j(\gamma))_j$ 满足连续系数齐次线性方程组，初值为零。由局部唯一性，整条局部曲线都留在 $X$。见 [Flow](../LeanPlayground/A36/Levi/Flow.lean)、[Locus](../LeanPlayground/A36/Levi/Locus.lean)、[Linear](../LeanPlayground/A36/Levi/Linear.lean) 和 [flow_locus](../LeanPlayground/A36/Levi/Invariance.lean)。

因此在 $S=\{y\in X:D(y)\ne0\}$ 的每一点，相对速度 $a_i=V_i(y)/y_i$ 构成一个 $r$ 维复线性空间。下文只在 $S$ 上取切方向。

## 3. 对数高度的极限

[cone](../LeanPlayground/A36/Levi/Cone.lean) 定义闭锥

$$
\mathcal C=\bigcap_{k\in\mathbb N}\overline{\{Y(y)/R:y\in S,\ R>k\}}.
$$

它恰由 $R_j\to+\infty$ 时的序列极限构成，并对正实数倍封闭。锥中每个向量均满足第 2 节的零和与频率约束。把趋近序列交给 [Cubic.flags](../LeanPlayground/A36/Cubic/Flags.lean)，得到两个方向的旗标。

锥中确有非零向量。由 $r>0$，可将某个超越坐标扩充为 $\mathbb C$ 在 $K$ 上的超越基。把这些基元平移一个正整数并延拓为域自同构，保持全部代数关系和 $D\ne0$，同时使指定坐标的模任意大。取 $R=\|Y(y)\|_\infty$，在单位球面取收敛子列即得。见 [unbounded](../LeanPlayground/A36/Levi/Unbounded.lean)、[cone_nonzero](../LeanPlayground/A36/Levi/Cone.lean)。

## 4. 用齐次三次函数选出高度

定义未归一化的矩 $M_j(u)=\sum_{i,k}|u_i-u_k|^j$。取 $\tau=1/4000000$，$\varepsilon=\tau n^2/(3n^2)^3$。在 $\mathcal C$ 与球面 $\sum_i u_i^2=n$ 的紧交集上最小化

$$
H(u)=M_3(u)-\varepsilon M_1(u)^3.
$$

记极小点为 $w$，$\lambda=H(w)/n^2$。因为均值为零，$M_2(w)=2n^2$。用 $|t|\le t^2+1$ 和 $t^2\le |t|^3+1$ 得 $0<M_1(w)\le3n^2$、$M_3(w)\ge n^2$，所以 $\lambda\ge0$ 且

$$
M_3(w)/n^2\le\lambda+\tau.
$$

对非零 $u\in\mathcal C$，写 $u=sv$，其中 $s>0$ 且 $\sum_i v_i^2=n$。齐次性和 $s^3\ge3s^2/2-1/2$ 给出

$$
H(u)\ge s^3\lambda n^2
\ge \tfrac34\lambda M_2(u)-\tfrac12\lambda n^2.
$$

后一界也适用于零向量，在 $u=w$ 时取等。再对 $M_1(u)^3$ 使用在 $M_1(w)$ 处的切线下界。令 $d=3\varepsilon M_1(w)^2>0$，就得到 $w$ 在整个锥上最小化

$$
\Phi(u)=M_3(u)-d M_1(u)-\tfrac34\lambda M_2(u).
$$

这一变换把球面约束消去了。见 [choose_minimum](../LeanPlayground/A36/Levi/Homogeneous.lean)。

## 5. 在每个间距处用二次式从上方相切

固定 $\delta=1/4000000$，任取 $L>0$。考虑单变量函数 $g(t)=|t|^3-d|t|-\tfrac34\lambda t^2$。在每个 $x=w_i-w_j$ 附近，用一个二次式从上方接触它。二次项系数取为

$$
A_{ij}=3|w_i-w_j|+\delta-\tfrac34\lambda-L\mathbf 1_{w_i=w_j}.
$$

- 当 $x>0$，匹配一阶导数后，二次式的增量减去 $g$ 的增量恰为 $(t-x)^2(\delta-(t-x))$。在足够小的邻域里，除接触点外严格为正。$x<0$ 时取反即可。
- 当 $x=0$，线性项取零。差值为 $(\delta-L)t^2+d|t|-|t|^3$，在足够小的去心邻域内也严格为正。这里 $d>0$ 很关键，它允许 $L$ 任意大。

所有有序对只有有限多个，故可取共同邻域。又因为锥内向量均值为零，若 $u\ne w$ 则至少一个间距改变。合计得到，存在 $B$ 使得 $w$ 在 $\mathcal C$ 上是下式的严格局部极小点

$$
Q(u)=\sum_{i,j}\left[A_{ij}(u_i-u_j)^2+B_{ij}(u_i-u_j)\right].
$$

只比较函数增量，常数项可省去。这个步骤避免了在零间距处对绝对值求二阶导数。见 [strict_support](../LeanPlayground/A36/Levi/Support.lean)。

## 6. 回到有限尺度，并排除分母为零的点

在 $w$ 的严格极小邻域内取小球。存在半径 $\rho>0$、尺度 $R>0$、试探点 $p\in S$ 及间隔 $\eta>0$，使 $Y(p)/R$ 落在开球内，而 $S$ 中任何映到球面的 $y$ 都满足

$$
Q(Y(y)/R)>Q(Y(p)/R)+\eta.
$$

否则沿趋近 $w$ 的序列取间隔趋零的反例，在紧球面取极限。由锥的定义，这样得到的另一个锥中点的函数值至多为 $Q(w)$，矛盾。见 [separating_sphere](../LeanPlayground/A36/Levi/Cone.lean)。

固定上述 $R$，$X$ 中映入闭球的点组成紧集，因为对数高度有界使坐标模有界，且整个闭集 $X$ 上没有零坐标。在此紧集上最大化

$$
|D(y)|\exp[-TQ(Y(y)/R)].
$$

试探点给出正值，故最大点满足 $D(y)\ne0$。取足够大的 $T>0$，利用 $\eta$ 和紧集上 $|D|$ 的上界，可排除球面。取负对数，得到 $X$ 上的相对局部极小点，目标函数为 $TQ(Y/R)-\log|D|$。见 [finite_minimum](../LeanPlayground/A36/Levi/Barrier.lean)。

## 7. 将两个实方向的二阶导数相加

从上一步的点出发，分别沿 $V$ 和 $\mathrm iV$ 解实时间方程。沿第一条曲线，多项式 $P$ 的前两阶导数记为 $v,b$。沿第二条曲线，它们是 $\mathrm i v,-b$，因为每作用一次向量场就引入一次系数。若 $P$ 在初始点取值 $p\ne0$，则沿第一条曲线

$$
(\log |P|)'=\operatorname{Re}(v/p),\qquad
(\log |P|)''=\operatorname{Re}\left((bp-v^2)/p^2\right).
$$

两条曲线的二阶导数互为相反数。将此结论用于各坐标和 $D$，可知线性项以及分母项的贡献都抵消。对二次项，两个一阶导数的平方之和是 $|a_i-a_j|^2/R^2$。由于极小点处两条曲线的二阶导数都非负，除去正因子 $2T/R^2$ 后得到

$$
0\le \sum_{i,j} A_{ij}|a_i-a_j|^2. \tag{2}
$$

见 [Jet](../LeanPlayground/A36/Levi/Jet.lean)、[log_harmonic](../LeanPlayground/A36/Levi/LogJet.lean)、[quadratic_test](../LeanPlayground/A36/Levi/Quadratic.lean) 和 [cone_test](../LeanPlayground/A36/Levi/Barrier.lean)。

## 8. 同时满足所有等高约束

每个 $L$ 给出一个 $r$ 维速度空间，取其中一组复正交单位基。由有限维紧性，沿 $L\to\infty$ 取收敛子列，极限仍是一组正交单位向量，仍满足原始频率约束。式 (2) 的右端随 $L$ 递减，所以极限向量对每个固定的 $L\ge0$ 都满足式 (2)。

若 $w_i=w_j$ 而 $a_i\ne a_j$，令 $L$ 增大就会违反式 (2)。这给出了所需的等高约束。再取 $L=0$，利用 $\sum_{i,j}|a_i-a_j|^2=2n$，对每个基向量得到

$$
(\lambda-\tfrac43\delta)n
\le 2\sum_{i,j}|w_i-w_j|\,|a_i-a_j|^2.
$$

对全部 $r$ 个向量求和，用第 4 节的 $\lambda$ 下界及 $\tau+4\delta/3\le10^{-6}$，即得式 (1)。见 [Frame](../LeanPlayground/A36/Levi/Frame.lean)、[limit_frame](../LeanPlayground/A36/Levi/Limit.lean) 和 [cubic_bound](../LeanPlayground/A36/Levi/Exclude.lean)。

这里始终固定第 4 节选出的 $w$。给出傅里叶旗标的序列和给出正交单位向量的序列可以不同。[Cubic.contradiction](../LeanPlayground/A36/Cubic/Contradiction.lean) 所需的全部输入因此同时成立。
