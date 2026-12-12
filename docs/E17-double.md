# 两份反对称态何时能精确制备一对 Bell 态？

[结论表](../README.md) · [分类定理](../LeanPlayground/E17/DoubleConverse.lean) · [三维双向协议](E17-two.md) · [独立检查](../checks/E17Finite.lean)

令 $R=\alpha_d^{\otimes 2}$，$d\ge2$，目标为一对 Bell 态的投影 $\Phi_2$。允许任意有限完备可分操作（SEP），即一族 $K_s=A_s\otimes B_s$，每方的算子均从 $d^2$ 维映到两维，且 $\sum_s K_s^\dagger K_s=I$。

**精确制备的充要条件为 $d\le3$。** [DoubleConverse](../LeanPlayground/E17/DoubleConverse.lean) 的 `E17.two_copy_sep_iff` 证明

$$
\left(\exists\,\{K_s\}\ \text{满足上述条件},\quad
\sum_s K_s R K_s^\dagger=\Phi_2\right)
\quad\Longleftrightarrow\quad d\in\{2,3\}.
$$

$d=2,3$ 时，[零误差构造](E17-sparse.md) 给出具体的完备算子族。以下证明反方向。上界允许双方任意联合处理各自持有的两份输入，算子的行可以稠密，也可以跨副本纠缠。

## 1. 非零概率的完美分支中，行重排矩阵的秩至多为二

固定一个分支，令 $T=(A\otimes B)R(A\otimes B)^\dagger$。用 [DoubleCost](../LeanPlayground/E17/DoubleCost.lean) 的 `gain` 与 `loss` 记

$$
g=2\operatorname{Tr}(\Phi_2 T),\qquad
\ell=2\operatorname{Tr}(T)-g\ge0.
$$

精确输出时所有分支损失之和为零。因此每个分支都满足 $\ell=0$，由正半定性知 $T=\operatorname{Tr}(T)\Phi_2$。零迹分支的得分为零。以下先考虑非零迹分支。

将 $A$ 的第 $i$ 行按两份输入标签重排成 $d\times d$ 矩阵 $X_i$，同样从 $B$ 得到 $Y_j$。对 $j=1-i$，有 $T_{ij,ij}=0$。正半定性保证 $A\otimes B$ 的这一行乘以 $R$ 后为零。展开两个反对称因子，对 $X=X_i$ 和 $Z=Y_j$ 得到

$$
X_{ra}Z_{sb}-X_{rb}Z_{sa}-X_{sa}Z_{rb}+X_{sb}Z_{ra}=0
\qquad(\forall r,s,a,b).
$$

这是 [DoubleMixed](../LeanPlayground/E17/DoubleMixed.lean) 的 `mixed_zero`。由于 $T_{jj,jj}>0$，有 $Z\ne0$。[DoubleRank](../LeanPlayground/E17/DoubleRank.lean) 的 `rank_two` 由此推出 $\operatorname{rank}X\le2$。写 $x_r,z_r$ 为两个矩阵的行向量，恒等式即 $x_r\wedge z_s=x_s\wedge z_r$。

- 若某对行号 $s,t$ 使 $u=x_s+x_t$ 与 $v=z_s+z_t$ 线性无关，则 $u\wedge z_r=x_r\wedge v$。再与 $u$ 做外积，可知每个 $x_r$ 都在 $u,v$ 张成的平面内。
- 若对所有 $s,t$ 上述两向量都线性相关，先取 $s=t$，再展开一般的行和，得到 $x_s\wedge z_t+x_t\wedge z_s=0$。结合原等式可知所有 $x_s\wedge z_t=0$。固定一个非零的 $z_t$，每个 $x_s$ 都与它成比例。

## 2. 两个单坐标交换项控制整体交换项

记 $h(M)=\operatorname{Tr}(M^\dagger M)$，$V=[d(d-1)]^2$。现在取同一个输出行号，令 $X=X_i$，$Y=Y_i$。[DoubleEntry](../LeanPlayground/E17/DoubleEntry.lean) 的 `entry` 对任意滤波器给出

$$
V T_{ii,ii}=h(X)h(Y)-h(X^\dagger Y)-h(XY^\dagger)
 +|\operatorname{Tr}(X^\dagger Y)|^2.
$$

其中两个负项来自只交换一个坐标，最后一项来自同时交换两个坐标。对秩至多为二的矩阵 $M$，取其像空间上的正交投影 $P$。由 $PM=M$ 与柯西不等式有 $|\operatorname{Tr}M|^2\le h(P)h(M)\le2h(M)$。上节的秩界使这个估计同时适用于 $X^\dagger Y$ 和 $XY^\dagger$。两者的迹互为共轭，故两个估计取平均即得

$$
|\operatorname{Tr}(X^\dagger Y)|^2 \le h(X^\dagger Y)+h(XY^\dagger).
$$

[DoubleTrace](../LeanPlayground/E17/DoubleTrace.lean) 的 `cancel` 验证了这一步。再用 $T$ 的正半定性控制非对角元并用柯西不等式合并两行，[DoubleLeaf](../LeanPlayground/E17/DoubleLeaf.lean) 的 `leaf` 得到

$$
Vg\le \left(\sum_{i=0}^1\sqrt{h(X_i)h(Y_i)}\right)^2
\le h(A)h(B)
\quad\text{当 }\ell=0.
$$

对完备算子族有 $\sum_s h(A_s)h(B_s)=\operatorname{Tr}I=d^4$。因此精确制备要求 $2=\sum_s g_s\le d^4/V=(d/(d-1))^2$。当 $d\ge4$ 时右端至多为 $16/9<2$，产生矛盾。

## 3. 为什么增加分支数也无法让误差趋零

上节的分支界使用了 $\ell=0$。若 $d\ge4$，可在 $1/V$ 与 $2/d^4$ 之间取常数 $c$。对 $h(A)=h(B)=1$ 的滤波器，满足 $g\ge c$ 的集合是紧集。若非空，连续函数 $\ell$ 在该集合上的最小值严格为正，$g$ 的最大值有限。因此存在 $C\ge0$ 使 $g\le c+C\ell$，并且这条不等式在 $g<c$ 时也成立。若集合为空可取 $C=0$。

[DoubleCompact](../LeanPlayground/E17/DoubleCompact.lean)、[DoubleScale](../LeanPlayground/E17/DoubleScale.lean) 与 [DoubleBudget](../LeanPlayground/E17/DoubleBudget.lean) 的 `budget` 用齐次性将估计推广到任意滤波器，得到 $g\le c\,h(A)h(B)+C\ell$。设完整输出的 Bell 测试通过概率为 $F$。对全部分支求和可得

$$
2F\le c d^4+2C(1-F),\qquad
1-F\ge\frac{2-c d^4}{2(1+C)}>0.
$$

Bell 测试本身给出迹距离下界。[DoubleConverse](../LeanPlayground/E17/DoubleConverse.lean) 的 `E17.two_copy_error` 将此界用于全部有限完备可分操作，`E17.two_copy_closure` 利用[有限通信记录的乘积分解](../LeanPlayground/E17/RunProduct.lean) 和逼近论证，将下界延伸到固定输入可达的双向 LOCC 输出态闭包。这一步的紧性论证针对固定的 $d$，所得常数与分支数、协议轮数无关。

## 4. 同一个常数覆盖所有维数和目标长度

[SmallThreshold](../LeanPlayground/E17/SmallThreshold.lean) 的 `short_sep_iff` 分类了 $d\ge2$、$0\le n\le2$ 及任意 $k\ge0$ 的全部精确可分转换。可行情形恰为

$$
k=0\quad\lor\quad (d=2\ \land\ k\le n)\quad\lor\quad(d,n,k)=(3,2,1).
$$

其余情形共用一个正误差下界。设第三节给出的四维常数为 $\varepsilon_4$，可取

$$
\varepsilon=\min\{\varepsilon_4,1/50\}>0.
$$

证明只需在 $(4,2,1)$ 使用紧致性。[SepNegativity](../LeanPlayground/E17/SepNegativity.lean) 的 `ProductTP.conj_right` 通过部分转置完备性等式，证明逐项共轭 Bob 的算子后仍然完备。将部分转置输入的正负两部分分别传过这个算子族，得到 `SepScoreAt.negativity`，从而 $2^k(1-\delta)\le (1+2/d)^n$。对两份输入、一对目标、$d\ge5$，右边至多为 $(7/5)^2=49/25$，于是 $\delta\ge1/50$。当 $d\ge3$ 而 $n\le1$ 时，正目标的测试通过概率至多为 $5/6$。当 $d\ge3$、$n=2$、$k\ge2$ 时，至多为 $25/36$。当 $d=2$ 且 $k>n$ 时，至多为 $1/2$。这些情形也满足同一条误差界。

`short_error` 和 `short_closure` 把 $\exists\varepsilon>0$ 放在 $d,n,k$ 的全称量词之前。$1/50$ 不能直接用作四维下界，当前证明没有算出 $\varepsilon_4$ 的具体数值。

## 适用范围

$d=3$ 的精确构造给出联合完备的乘积算子族。[Grid.separation](../LeanPlayground/E17/GridSeparation.lean) 证明，若双方的终端算子逐行稀疏，则有限轮局域测量树无法精确制备目标态。[更一般的限制](E17-grid.md) 允许每条记录只有一方的终端算子至多有两个非零列。

这里的完整分类只覆盖至多两份输入。增加输入副本数后，行向量重排成更高阶张量，上面的二阶矩阵秩论证不能直接用于确定一般双向 LOCC 的渐近蒸馏率。
