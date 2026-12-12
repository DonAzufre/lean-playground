# 三维 XOR 模型的最优值与块长无关

[返回结论表](../README.md) · [目标函数与上确界](../LeanPlayground/E17/MergeProduct.lean#L119-L161) · [数值区间及与 LOCC 的关系](../LeanPlayground/E17/MergeOptimum.lean)

对三维反对称态，联合设计多个坐标的选位信号能否提高每份净收益？在下文规定的 XOR 振幅和谱熵成本下，**任意正块长的上确界都等于单坐标的上确界**。记这个共同的值为 $V$，Lean 证明了

$$
0.5255045858 < V \le 0.525504586, \qquad V \le D_3.
$$

这里 $D_3$ 是一般双向 LOCC 的可蒸馏纠缠率。上界 $0.525504586$ 只限制 $V$。由这两条不等式可以推出 $D_3>0.5255045858$，推不出 $D_3\le 0.525504586$。

## 1. 允许哪些信号，怎样计分

固定 Bob 一侧的基标签后，每个位置有两个可能的 Alice 标签，也有两个可供 Bob 删去的标签。把这两个候选按同一顺序编码为 $0,1$。用 $x_i$ 表示 Alice 的标签，用 $y_i$ 表示拟删去的标签。当 $x_i\ne y_i$ 时，保留的二维空间包含两个端点。这里的固定标签用于描述条件振幅，不要求协议公开测量基标签。

取 $n\ge 1$，令 $X=\{0,1\}^n$。允许任意满足 $\sum_{z\in X} F(z)^2=1$ 的实函数 $F$，包括有负振幅和坐标间相关性的信号。模型要求联合振幅矩阵具有形式

$$
M_{xy}=2^{-n/2} F(x\oplus y).
$$

前面的因子对应均匀的 $x$。振幅只依赖逐位异或得到的串 $z=x\oplus y$，因此 $z$ 的概率为 $F(z)^2$。若 $|z|$ 是其中 $1$ 的个数，平均保留数就是

$$
G(F)=\sum_z |z|F(z)^2.
$$

[MergeBits](../LeanPlayground/E17/MergeBits.lean) 定义了位串、单坐标翻转和 `gross`。[MergeXor](../LeanPlayground/E17/MergeXor.lean#L77-L105) 的 `xor_law`、`xor_mass`、`xor_gross` 分别核对异或串的分布、总概率和平均保留数。

令 $W_{wz}=2^{-n/2}(-1)^{w\cdot z}$，其中内积按模二计算。记 $\widehat F=WF$ 和 $q(w)=\widehat F(w)^2$。[Walsh 正交性与 Parseval 等式](../LeanPlayground/E17/MergeWalsh.lean#L65-L90) 保证 $q$ 是概率分布。计算 $M$ 对每个 Walsh 基向量的作用，还可得到

$$
MW=W\operatorname{diag}(\widehat F),\qquad
W^{\mathsf T}M^{\mathsf T}MW=\operatorname{diag}(q).
$$

所以 $q$ 正是归一化 Gram 矩阵的特征值，见 [`xor_eigenvectors` 与 `xor_gram`](../LeanPlayground/E17/MergeXor.lean#L53-L74)。模型把这些特征值的 Shannon 熵计作成本，按每份输入计算的目标为

$$
R_n(F)=\frac{G(F)-H(q)}{n},\qquad
H(q)=-\sum_w q(w)\log_2 q(w).
$$

零概率项按零计。下文只优化这个明确定义的函数。

## 2. 为什么坐标间的相关性不能提高上确界

记 $w^{(i)}$ 为翻转第 $i$ 位的串。把 $F(z)$ 乘以 $(-1)^{z_i}$，会把其 Walsh 系数从 $w$ 平移到 $w^{(i)}$。于是第 $i$ 位的保留概率满足

$$
\begin{aligned}
\Pr(z_i=1)
&=\tfrac12-\tfrac12\sum_w \widehat F(w)\widehat F(w^{(i)})\\
&\le \tfrac12+\tfrac12\sum_w \sqrt{q(w)q(w^{(i)})}.
\end{aligned}
$$

这是 [`walsh_bound`](../LeanPlayground/E17/MergeWalsh.lean#L115-L124) 中逐坐标相加的估计。

令 $T\sim q$，固定除第 $i$ 位外的其余位 $T_{-i}=u$。与 $u$ 相容的两个串的质量记为 $a,b$，其中 $b$ 对应第 $i$ 位取 $1$。若 $a+b>0$，记 $r_i(u)=b/(a+b)$。计入上式求和前的 $1/2$ 后，这两个串合计贡献

$$
\sqrt{ab}=(a+b)\sqrt{r_i(u)(1-r_i(u))}.
$$

另一方面，记二元熵为 $h_2(r)=-r\log_2 r-(1-r)\log_2(1-r)$。由熵的链式法则和条件熵的单调性可得

$$
H(q)\ge \sum_i H(T_i\mid T_{-i})
=\sum_i \mathbb E\, h_2(r_i(T_{-i})).
$$

[MergeEntropy](../LeanPlayground/E17/MergeEntropy.lean#L134-L146) 的 `entropy_chain` 直接对位数归纳，用两项对数和不等式证明这个方向。代码对每个 $w$ 使用比值 $q(w)/(q(w)+q(w^{(i)}))$。同一对里的两个比值互补，二元熵相等。两项都为零时，权重也为零。

因此，令 $g(r)=\tfrac12+\sqrt{r(1-r)}-h_2(r)$，就有

$$
R_n(F)\le \frac1n\sum_i\mathbb E\,g(r_i(T_{-i}))
\le \sup_{0\le r\le1}g(r).
$$

[`walsh_ceiling`](../LeanPlayground/E17/MergeCeiling.lean#L66-L81) 把任意标量上界提升为所有块长的上界。整个推导允许 $q$ 是任意联合分布。

## 3. 乘积信号给出反向不等式

对任意 $0\le r\le1$ 取

$$
F_r(z)=\prod_{i=1}^n
\frac{\sqrt{1-r}-(-1)^{z_i}\sqrt r}{\sqrt2}.
$$

每个位置保留的概率恰为 $\tfrac12+\sqrt{r(1-r)}$。单坐标 Walsh 系数为 $\sqrt{1-r}$ 和 $-\sqrt r$，故 $q$ 是参数 $r$ 的伯努利乘积分布，成本恰为 $n h_2(r)$。因此 $R_n(F_r)=g(r)$。

[MergeProduct](../LeanPlayground/E17/MergeProduct.lean#L102-L161) 的 `product_gain` 给出这个构造，`steering_supremum` 由两向不等式得到

$$
\sup_{\sum_z F(z)^2=1} R_n(F)=\sup_{0\le r\le1}g(r)=V
\qquad(n\ge1).
$$

## 4. 数值证书与操作意义

[MergeScalar](../LeanPlayground/E17/MergeScalar.lean) 的 `scalar_upper` 用对称性把参数限制到 $[0,1/2]$，再令 $t=\sqrt{r/(1-r)}$。证明在 $1/8$ 与 $1/3$ 处分段，利用对数的切线估计和三次多项式的非负性覆盖整个区间。[MergeCeiling](../LeanPlayground/E17/MergeCeiling.lean#L79-L81) 的 `walsh_upper` 由此给出任意信号的数值上界。下界取 $r=0.0038444960568841304$，用有理数证书核对该点的函数值。[MergeOptimum](../LeanPlayground/E17/MergeOptimum.lean) 的 `steering_bounds` 合并两端估计。

同一文件的 `steering_le_LOCC` 证明 $V\le D_3$。证明只需对 $0<r<1/2$ 的标量族调用已有的压缩速率定理，再由对称性和端点计算覆盖完整区间。它没有为每个相关信号 $F$ 构造可执行的 LOCC 仪器，也没有证明所有协议都必须支付 $H(q)$ 的成本。放宽异或形式、改变成本或允许其他交互方式后，本文的上界不再直接适用。
