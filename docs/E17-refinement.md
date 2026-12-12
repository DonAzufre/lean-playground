# 为什么三维蒸馏率严格低于第四矩上界

[问题和速率定义](E17.md) · [原第四矩证明](E17-converse.md) · [严格上界的 Lean 入口](../LeanPlayground/E17/RefinedConverse.lean)

设输入是 $n$ 份三维反对称态，目标是 $k$ 对 Bell 态。记 $F$ 为对完整输出做归一化 Bell 投影测试的通过概率，$s=2^k F$ 为未归一化分数。[RefinedConverse](../LeanPlayground/E17/RefinedConverse.lean) 给出如下结论。

| Lean 定理 | 结论 |
| --- | --- |
| `E17.strict_fourth` | 双向 LOCC 蒸馏率 $D_3<\log_2(81/8)/5$。 |
| `E17.strict_fourth_sep` | 有限完备可分操作的两种速率 `rate sepBlock` 和 `fixedRate sepBlock` 都严格低于同一阈值。 |
| `E17.strict_fourth_finite` | 存在 $27/17\le a<(81/8)^{1/5}$，使每个 `SepScore` 都满足 $s\le a^n$。 |
| `E17.strict_bell_bound` | 存在上述范围内的统一底数 $a$，使所有有限轮 LOCC 协议均满足 $F\le a^n/2^k$。 |

这里的 $a$ 与输入长度、输出长度、协议树都无关。Lean 证明了严格间隔的存在性，未给出间隔的数值下界。$27/17$ 用于证明中选取截断参数，不能据此推断可达速率。三维精确值仍待确定。

## 1. 只需改进一部分支撑向量的第四矩

对三维反对称基 $E_a=(\varepsilon_{aij})_{ij}$，定义

$$
C(v)=\sum_{x\in\{0,1,2\}^n}v_x\bigotimes_{t=1}^n E_{x_t},
\qquad h(M)=\operatorname{Tr}(M^\dagger M).
$$

[CubeSupport](../LeanPlayground/E17/CubeSupport.lean) 与 [RefineCode](../LeanPlayground/E17/RefineCode.lean) 证明支撑空间中的矩阵都可写成 $C(v)$，且 $h(C(v))=2^n\|v\|^2$。$v$ 的各坐标可以纠缠。

[RefineBasic](../LeanPlayground/E17/RefineBasic.lean) 中的 `small v` 要求对每个单位乘积向量 $U=u_1\otimes\cdots\otimes u_n$ 都有

$$
|\langle U,v\rangle|^2\le (17/18)^n\|v\|^2.
$$

证明的核心是 `E17.Refine.improved`。它给出一个与 $n,v$ 无关的 $0<b<1$，使满足 `small` 的 $v$ 都有

$$
8^n\operatorname{Tr}\big((C(v)C(v)^\dagger)^4\big)
\le b^n h(C(v))^4. \tag{1}
$$

原第四矩界对应 $b=1$。限制到 `small` 的原因见第 6 节。凡是需要更强估计的协议分支，其截断矩阵在支撑空间中的投影都会满足这个条件。

## 2. 在第四矩的比较链末端保留一次交换

令 $e=1/10000$，$S$ 交换两个三维寄存器，$T=(1-e)I+eS$。在[原六步比较链](E17-converse.md)的最后一步，[Gram/Swap](../LeanPlayground/E17/Gram/Swap.lean) 把终点 $2I$ 换成 $2[(1-e)I+eS_{02}]$，其中 $S_{02}$ 交换从零编号的第 0 和第 2 个副本。前五步证书不变，最后一步的两种符号分别由 [SwapMinus](../LeanPlayground/E17/Gram/SwapMinus.lean) 和 [SwapPlus](../LeanPlayground/E17/Gram/SwapPlus.lean) 验证。

对作用于 $q$ 个三维寄存器的矩阵 $A$，简记

$$
\tau_A(v)=\operatorname{Re}\langle v^{\otimes q},A^{\otimes n}v^{\otimes q}\rangle.
$$

这里每个 $A$ 作用于同一坐标在 $q$ 个副本中的寄存器。[RefineTensor](../LeanPlayground/E17/RefineTensor.lean) 处理这种指标重排。对单位 $v$，四副本中未交换的两个副本各贡献 1。[RefinePair](../LeanPlayground/E17/RefinePair.lean) 的 `pair_bound` 因此得到

$$
8^n\operatorname{Tr}\big((C(v)C(v)^\dagger)^4\big)
\le \tau_T(v)\,h(C(v))^4.
$$

以下只需对满足 `small` 的单位 $v$ 证明 $\tau_T(v)\le b^n$。`extend_bound` 用齐次性恢复任意长度的向量，并单独处理零向量。

## 3. 用 1024 个辅助副本放大交换测试

取一个中心副本和 $m$ 个辅助副本。每个坐标上令 $T_j=(1-e)I+eS_{0j}$，只交换中心和第 $j$ 个辅助副本。按固定顺序相乘得到 $K=T_1\cdots T_m$，对应 `mixer m`。这些副本是矩估计中的数学变量，协议仍然只接收 $n$ 份输入。

在 $T^{\otimes n}$ 的第二个副本上用 $v$ 收缩，得到作用于中心副本的自伴矩阵

$$
D_v=(I\otimes\langle v|)\,T^{\otimes n}\,(I\otimes|v\rangle).
$$

每个辅助副本只参与一次交换。依次收缩它们，[RefineJensen](../LeanPlayground/E17/RefineJensen.lean) 证明 $\tau_K(v)=\operatorname{Re}\langle v,D_v^m v\rangle$。取 $m=2^{10}=1024$。对自伴矩阵连续使用十次 Cauchy–Schwarz，得到

$$
\tau_T(v)^m\le\tau_K(v).
$$

$K$ 本身可以不自伴。[RefineSquaring](../LeanPlayground/E17/RefineSquaring.lean) 先对 $K$ 使用一次 Cauchy–Schwarz，再对自伴的 $K^\dagger K$ 重复平方。对任意整数 $\ell\ge0$ 都有

$$
\tau_K(v)^{2\cdot 2^\ell}\le\tau_{A_\ell}(v),
\qquad A_\ell=(K^\dagger K)^{2^\ell}. \tag{2}
$$

## 4. 选定一个与输入长度无关的有限次幂

现在只看一个坐标。每个基向量由长度 $q=m+1$ 的字符串 $x$ 标记，记 $h_a(x)$ 为符号 $a$ 在其中出现的次数。中心与各辅助位置的交换可把 $x$ 变成任意具有同一计数三元组的字符串，见 [RefineOrbit](../LeanPlayground/E17/RefineOrbit.lean)。记这些字符串组成的集合为 $O_x$。轨道平均矩阵为

$$
P_{xy}=\frac{\mathbf 1_{\{y\in O_x\}}}{|O_x|}.
$$

[RefineMix](../LeanPlayground/E17/RefineMix.lean) 的 `mix_limit` 证明 $A_\ell$ 逐项收敛到 $P$。理由是每一层都保持各轨道上的分量和，而且

$$
\|w\|^2-\|T_jw\|^2=e(1-e)\sum_x|w_x-w_{S_{0j}x}|^2.
$$

反复作用 $K^\dagger K$ 时，平方范数单调下降且有下界，每轮总损失趋零。每层损失都非负，因而趋零。由各层前后向量的差也趋零，可把这些估计放回同一轮的起点。轨道内任意两点的分量差遂趋零，分量和决定了共同极限。

局部矩阵有限，所以可选定一个 $\ell$ 使 $\sum_{x,y}|(A_\ell-P)_{xy}|\le1$。这个选择只取决于 $m$。接下来把每个差值乘上对应的矩阵单位，作为乘积展开的补项。这样就能对任意 $n$ 使用 $A_\ell$ 的**精确展开**，无需在取张量幂后控制近似误差。

## 5. 用有限相位展开轨道平均矩阵

目标是将局部矩阵写成

$$
A(x,y)=\sum_i w_i\prod_{j=1}^q u_{ij}(x_j)\prod_{j=1}^q z_{ij}(y_j),
\qquad \|u_{ij}\|=\|z_{ij}\|=1,
$$

并控制系数绝对值之和。系数可以是复数。以下展开只使用有限求和。

固定一种实际出现的计数 $h=(h_0,h_1,h_2)$，记 $O_h$ 为其轨道，$p_a=h_a/q$。取 $\zeta$ 为 $m+2$ 次本原单位根，令三个相位指标 $s_a$ 独立遍历 $0,\ldots,m+1$。定义单位向量 $u_s(a)=\sqrt{p_a}\,\zeta^{s_a}$。对相位取均匀平均就能提取指定的计数。式中计数为零的因子取 1。

$$
\mathbb E_s\left[\zeta^{-\sum_a s_a h_a}\prod_j u_s(x_j)\right]
=\mathbf 1_{\{x\in O_h\}}\prod_a p_a^{h_a/2}.
$$

这是有限几何级数恒等式，因为各计数都小于 $m+2$。对矩阵的行与列分别作一次独立平均，再除以

$$
c_h=|O_h|\prod_a p_a^{h_a},
$$

便得到 $P$ 在该轨道上的矩阵块。这个块的系数绝对值之和为 $1/c_h$。

为什么 $1/c_h$ 不会太大？在按 $p$ 独立抽取 $q$ 个符号时，$c_h$ 就是得到计数 $h$ 的概率。[RefineCount](../LeanPlayground/E17/RefineCount.lean) 用 $|O_h|=q!/\prod_a h_a!$ 和 $r^s r!\le r^r s!$ 证明其概率至少与任何其他计数一样大。计数三元组至多有 $(m+2)^3$ 种，故 $c_h\ge(m+2)^{-3}$。对所有块求和，[RefineDesign](../LeanPlayground/E17/RefineDesign.lean) 得到 $P$ 的系数绝对值之和至多为 $(m+2)^6$。[RefineApprox](../LeanPlayground/E17/RefineApprox.lean) 加入第 4 节的补项后，$A_\ell$ 的系数绝对值之和至多为 $(m+2)^6+1$。

把同一展开用于全部 $n$ 个坐标，再按副本重排。每个副本产生两个与单位乘积向量的内积，必要时对局部向量取复共轭。`small` 保证两个内积的模之积至多为 $(17/18)^n$。共有 $q=m+1$ 个副本，而系数总和只需按坐标计入。[RefineExpansion](../LeanPlayground/E17/RefineExpansion.lean) 的 `expansion_bound` 给出

$$
\tau_{A_\ell}(v)
\le\left[\big((m+2)^6+1\big)(17/18)^{m+1}\right]^n=t^n.
$$

这就解释了为什么取 $m=1024$。由 $1025=25\cdot41$ 和 $(17/18)^{25}\le1/4$，可用有理数运算验证 $0<t<1$。结合式 (2)，[RefineDecay](../LeanPlayground/E17/RefineDecay.lean) 取 $b=t^{1/(m\cdot2\cdot2^\ell)}$，得到 $\tau_T(v)\le b^n$，完成式 (1)。严格性来自 $t<1$ 与 $\ell$ 有限。

## 6. 为什么这些向量足以控制所有分支

令 $r=3^n$，$R=\alpha_3^{\otimes n}$。沿用[原第四矩证明的截断](E17-converse.md)，对一个叶子分支的局部矩阵 $A,B$ 记

$$
u=h(A)h(B),\qquad Z=A^\dagger Q\overline B,\qquad
\operatorname{vec}M=R\operatorname{vec}Z,\qquad
f=\operatorname{Re}\operatorname{Tr}(Z^\dagger M).
$$

给定截断参数 $L>0$，[Resolvent](../LeanPlayground/E17/Resolvent.lean) 与 [StrongCut](../LeanPlayground/E17/StrongCut.lean) 在 $A\ne0$ 时取 $Q=(I+LAA^\dagger/h(A))^{-1}$，在 $A=0$ 时取 $Q=I$。它自伴并满足 $h(QA)\le h(A)$。写 $M=C(v)$。由 $rR^2=R$ 得 $f=r h(M)=6^n\|v\|^2$。对任意单位乘积向量 $U$，有

$$
\operatorname{Tr}(C(U)^\dagger Z)=6^n\langle U,v\rangle,\qquad
|\operatorname{Tr}(C(U)^\dagger Z)|^2\le u.
$$

第一式来自 $R$ 在支撑空间上按 $1/r$ 缩放及反对称基的正交性。第二式利用了 $C(U)$ 是收缩映射。单坐标上，若 $w$ 是单位向量，则 $I-C(w)C(w)^\dagger=\overline w\,w^{\mathsf T}\succeq0$。张量积保持收缩性，再对 $QA\,C(U)$ 与 $\overline B$ 用 Cauchy–Schwarz 即得。[RefineOverlap](../LeanPlayground/E17/RefineOverlap.lean) 的 `overlap_small` 因此证明

$$
f>\frac{(27/17)^n}{r^2}u
\quad\Longrightarrow\quad
|\langle U,v\rangle|^2\le(17/18)^n\|v\|^2 .
$$

具体地，把 $u$ 的上界代入 $6^{2n}|\langle U,v\rangle|^2\le u$，再用 $f=6^n\|v\|^2$。每个坐标贡献的因子正好是 $(9/6)(17/27)=17/18$。

为把分支界合并，[RefineRate](../LeanPlayground/E17/RefineRate.lean) 取

$$
c=\max\{b,(27/17)^5\cdot8/81\}<1,\qquad
a=(81c/8)^{1/5},\qquad L=a^n .
$$

于是 $a\ge27/17$ 且 $a^5<81/8$。[StrongCut](../LeanPlayground/E17/StrongCut.lean) 中选取的 $Q$ 还满足 $h(I-Q)\le L$。若 $f\le Lu/r^2$，分支已经满足所需的界。否则上面的蕴含式使式 (1) 适用，从而

$$
Lf^8\le u^4\operatorname{Tr}((MM^\dagger)^4)
\le u^4\,8^{-n}c^n(f/r)^4 .
$$

用 $L^5 8^n=c^n r^4$ 约去正因子，仍得 $f\le Lu/r^2$。

最后，记该分支的未归一化输出为 $Y$。原截断估计给出 $s(Y)\le2f+2L\operatorname{Tr}Y$。完备性在 $R$ 和恒等矩阵上分别给出 $\sum\operatorname{Tr}Y=1$ 与 $\sum u=r^2$，故 $s\le4a^n$。[RefineFinite](../LeanPlayground/E17/RefineFinite.lean) 对同一个可分协议独立重复 $p$ 次，得到 $s^p\le4a^{np}$，消去常数 4 后即为 $s\le a^n$。

因此目标速率严格超过 $\log_2 a$ 时，Bell 测试通过概率随 $n$ 指数衰减。由 $\log_2 a<\log_2(81/8)/5$ 得到开头的严格速率界。
