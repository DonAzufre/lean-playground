# 反射项的单位平均界

[Mirror/Bound.lean](../LeanPlayground/A36/Mirror/Bound.lean) 中的
`A36.Mirror.bound` 控制偶函数空间的二次迹估计里出现的一个四重和。
本篇说明这个估计如何得到，以及为什么每个不同的大素因子只贡献一个常数。
下文没有写命名空间的 Lean 名称均属于 `A36.Mirror`。

## 1. 结论与归一化

设 $n$ 是正奇数，$R_n=\mathbb Z/n\mathbb Z$，$U_n=R_n^\times$，
$e_n(t)=\exp(2\pi i t/n)$。记

$$
 L(x,y,z,w)=(x+y)z+(x-y)w,\qquad
 Q_u(f,g)=\sum_{x,y,z,w\in R_n} f(x)f(y)g(z)g(w)e_n(uL(x,y,z,w)).
$$

对任意满足 $|f|,|g|\le 1$ 的两个复值函数，`bound` 给出

$$
 \boxed{\ \frac{1}{n^3}\left|\frac1{\varphi(n)}
 \sum_{u\in U_n} Q_u(f,g)\right|\le \prod_{p\mid n} B_p\ }.
 \tag{1}
$$

乘积只取不同的素因子。Lean 的陈述已乘去分母，绝对值放在单位求和之后。
[Factor.lean](../LeanPlayground/A36/Mirror/Factor.lean) 的 `factor` 和
[Weights.lean](../LeanPlayground/A36/Mirror/Weights.lean) 的 `amp`
使用下列有理数。$A_p$ 用于两个特征都非主时的素数阶估计。

| 素数 $p$ | $A_p$ | $B_p$ |
| --- | --- | --- |
| $p\le 7$ | 不使用 | $1$ |
| $11$ | $2/3$ | $70/100$ |
| $13$ | $605/1000$ | $628/1000$ |
| $p\ge17$ | $54/100$ | $56/100$ |

例如 $n=3^2\cdot11^2\cdot13$ 时，右边为 $(70/100)(628/1000)=0.4396$。
这里没有要求 $f,g$ 具有偶性，也不要求它们能按素因子分解。

应用时，对关于取负对称的集合 $S,T$ 取 $f=2\,1_S-1$，$g=2\,1_T-1$。
[A36.Moment.center](../LeanPlayground/A36/Moment/Center.lean) 将 $Q_u$ 展开为
$16\,\mathrm{reflected}-16n\,\mathrm{first}+n^2$，其中频率集合按单位置换。
因此 [A36.Moment.bound](../LeanPlayground/A36/Moment/Bound.lean)
里的反射误差为 $b^2\prod_{p\mid n}B_p/16$，$b$ 是该处的平移参数。
分母 $16$ 来自四个符号函数的展开。式 (1) 本身只处理这个误差所需的特征和。

## 2. 从一个单位平均到四个投影

以下 $\mathbb E$ 表示对指定单位群均匀取平均。乘法特征使用
`MulChar (ZMod n) ℂ`，在非单位处延拓为零，主特征也遵循这一约定。
[Basic.lean](../LeanPlayground/A36/Mirror/Basic.lean) 的 `kernel` 定义为

$$
 K_{\chi,\psi}(x,y,z,w)=
 \mathbb E_{a,b,c,d\in U_n}
 \chi(a)\chi^{-1}(b)\psi(c)\psi^{-1}(d)
 e_n\big(L(ax,by,cz,dw)\big).
$$

四个单位独立取值。对 $\chi,\psi$ 求和时，正交关系
$\sum_\chi\chi(a)\chi^{-1}(b)=\varphi(n)1_{a=b}$
先强制 $a=b$ 和 $c=d$，再利用 $ac$ 仍均匀分布，得到

$$
 \sum_{\chi,\psi} K_{\chi,\psi}(x,y,z,w)=
 \mathbb E_{u\in U_n}e_n(uL(x,y,z,w)).
$$

这是 [Projection.lean](../LeanPlayground/A36/Mirror/Projection.lean)
中的 `chars_cancel`、`paired_avg`、`sum_kernel`。为避免逐特征取绝对值时
损失特征总数，引入 `proj`

$$
 P_\chi f(x)=\mathbb E_{a\in U_n}\chi(a)f(ax),\qquad
 \sum_\chi |P_\chi f(x)|^2=\mathbb E_{a\in U_n}|f(ax)|^2\le1.
$$

平方和等式和上界分别由 `proj_norm` 和 `proj_le` 给出。由 `kernel_scaled`
可在与 $K_{\chi,\psi}$ 配对的四重和中，把四个输入依次换成
$P_{\chi^{-1}}f,P_\chi f,P_{\psi^{-1}}g,P_\psi g$，数值不变。
`proj_quad` 证明了这个换元，连同特征取逆的方向。

### 两种局部估计

`Cert n B` 是一组逐行不等式。须给出正权重 $h_\chi(z)$ 和函数 $D,E$，使

$$
 \begin{aligned}
 \sum_{y,w}|K_{\chi,\psi}(x,y,z,w)|\frac{h_\chi(w)}{h_\chi(z)}
     &\le D(x,\chi,z) &&\text{对所有 }\psi,\\
 \sum_z D(x,\chi,z)&\le E(x) &&\text{对所有 }\chi,\\
 \sum_x E(x)&\le n^3 B .
 \end{aligned}
 \tag{2}
$$

第一行的上界可依赖 $\chi$，这正是素数阶优化常数的余地。
[Weighted.lean](../LeanPlayground/A36/Mirror/Weighted.lean) 的 `Cert.weighted`
说明 (2) 足以控制四个投影模长与 $|K|$ 的乘积之和。先对左侧两因子使用
$2ab\le a^2+b^2$。交换 $x,y$ 并将 $\chi$ 取逆后，两项的总和相同。
接着对右侧两因子使用

$$
 2cd\le c^2\frac{h_\chi(w)}{h_\chi(z)}
        +d^2\frac{h_\chi(z)}{h_\chi(w)} .
$$

交换 $z,w$ 并将 $\psi$ 取逆后，两项再次相同。所需对称性是
[Symmetry.lean](../LeanPlayground/A36/Mirror/Symmetry.lean) 中的
`norm_kernel_swap_left` 和 `norm_kernel_swap_right`。剩下的和先按 (2)
消去 $y,w$，再用投影平方和依次消去 $\psi,\chi$。

[Envelope.lean](../LeanPlayground/A36/Mirror/Envelope.lean) 的 `Envelope n B`
要求一个对所有特征同时有效的函数 $F$，满足

$$
 |K_{\chi,\psi}(x,y,z,w)|\le F(x,y,z,w),\qquad
 \sum_{x,y,z,w} F(x,y,z,w)\le n^3 B .
 \tag{3}
$$

令 $h\equiv1$ 并对 $F$ 逐行求和即得 `Envelope.cert`。这个形式便于降低模数，
因为降模后出现的特征可以随原特征变化。

## 3. 素数阶 $n=p\ge11$

令 $\ell=p-1$，$\widehat\psi(v)=\sum_t\psi(t)e_p(vt)$，采用无归一化的正号傅里叶变换。
先对核中的 $c,d$ 求和，再令 $r=a/b$。两个变换在共同单位缩放下得到的因子互相抵消，
因此 [Double.lean](../LeanPlayground/A36/Mirror/Double.lean) 的 `kernel_paired` 给出

$$
 K_{\chi,\psi}(x,y,z,w)=\ell^{-3}\sum_{r\in R_p}\chi(r)
 \widehat\psi((rx+y)z)\widehat{\psi^{-1}}((rx-y)w).
 \tag{4}
$$

若 $\psi=1$，则 $\widehat\psi(v)=p1_{v=0}-1$。
若 $\psi\ne1$，则 $\widehat\psi(v)=\psi^{-1}(v)G(\psi)$，且
$|G(\psi)G(\psi^{-1})|=p$。对应定理为 `transform_principal`、
`transform_nonprincipal`、`gauss_pair_norm`。

### 3.1 两个非主特征

在四个坐标都非零时，式 (4) 再作 $r=(y/x)t$ 的代换。
除去模长一的因子和两个 Gauss 和，只需估计

$$
 S(\chi,\psi)=\sum_{t\notin\{0,1,-1\}}\chi(t)\psi(M(t)),\qquad
 M(t)=\frac{t+1}{t-1}.
$$

该式允许把 $\psi$ 换成逆特征。Lean 中除以零取零，$t=1$ 处的项随之为零。
[Local.lean](../LeanPlayground/A36/Mirror/Local.lean) 的 `nontrivial` 证明

$$
 |S(\chi,\psi)|\le\max\{(p-1)/2,\,2\sqrt p\}\le\ell A_p .
 \tag{5}
$$

最后一步数值比较在 [Entry.lean](../LeanPlayground/A36/Mirror/Entry.lean) 中完成。
这里不用 Weil 界，证明分两种情况。

**两个特征均非二次。** 由 $M(-t)=1/M(t)$ 和 $M(1/t)=-M(t)$，
把原和在 $t,-t,1/t,-1/t$ 四个换元下平均，得到

$$
 S=\frac14\sum_{t\notin\{0,1,-1\}}
 \big(\chi(t)+\psi(-1)\overline{\chi(t)}\big)
 \big(\psi(M(t))+\chi(-1)\overline{\psi(M(t))}\big).
$$

因为 $\chi^2,\psi^2$ 都非主，任一括号在整个单位群上的平方和为 $2\ell$。
$M$ 置换求和域，故 Cauchy 不等式给出 $\ell/2$。

**至少一个特征为二次。** $M$ 是对合，故交换两特征后可令 $\psi$ 为二次特征。
这时 $\psi(M(t))=\psi(t^2-1)$。若 $\chi(-1)=-1$，配对即得和为零。
否则由单位群的循环性可写 $\chi=\kappa^2$。按 $s=t^2$ 分组，原像数为 $1+\psi(s)$，
于是

$$
 S=\psi(-1)\big[J(\kappa,\psi)+J(\kappa\psi,\psi)\big],\qquad
 J(\alpha,\beta)=\sum_s\alpha(s)\beta(1-s).
$$

$\kappa$ 和 $\kappa\psi$ 都非主，两个 Jacobi 和的模均为 $\sqrt p$。
[Quadratic.lean](../LeanPlayground/A36/Mirror/Quadratic.lean) 的
`quadratic_bound` 利用 mathlib 的 `jacobiSum_mul_jacobiSum_inv` 验证这一步。

### 3.2 零坐标与主特征

令 $i$ 为 $x,y$ 中非零坐标数，$j$ 为 $z,w$ 中非零坐标数。下表的数均为
**$\ell^{i+j}|K_{\chi,\psi}|$ 的上界**。因每个指定为非零的坐标有 $\ell$ 种取值，
这个缩放正好消去对各个非零坐标求和的重数。行列次序均为 $2,1,0$。

$$
 \begin{array}{c|c}
 (\chi,\psi) & \text{上界矩阵}\\ \hline
 (1,1) &
 \begin{pmatrix}
 \ell(\ell+2)&\ell&\ell^2\\
 \ell&\ell&\ell\\
 \ell^2&\ell&1
 \end{pmatrix}\\[5pt]
 (\chi\ne1,1) &
 \begin{pmatrix}
 2p\ell&p\ell&0\\
 0&0&0\\
 0&0&0
 \end{pmatrix}\\[5pt]
 (\chi\ne1,\psi\ne1) &
 \begin{pmatrix}
 p\ell^2 A_p&0&0\\
 0&0&0\\
 0&0&0
 \end{pmatrix}
 \end{array}
$$

$(1,\psi\ne1)$ 取第二个矩阵的转置。两个特征都为主时，用 (4) 对两个例外比值
$r=\pm y/x$ 分别修正，见 [Principal.lean](../LeanPlayground/A36/Mirror/Principal.lean)
的 `principal_entry`。非主特征所在一侧只要有零坐标，对应的单位平均就消失。
恰有一个非主特征且四个坐标非零时，$M$ 换元后只缺两个单位，
故相应特征和的模至多二，见 `principal`。
所有情形由 `kernel_le_entry` 汇总到 `table` 和 `entry`。

### 3.3 权重如何选取

取 $h_\chi(z)=1$，仅当 $\chi\ne1$ 且 $z=0$ 时改为 $\ell A_p-2$。
例如固定 $x,z\ne0$ 且 $\chi\ne1$，把 (2) 的第一行乘以 $\ell^2$ 后，
$\psi=1$ 的上界为 $2p\ell+p\ell(\ell A_p-2)=p\ell^2 A_p$，
恰好等于 $\psi\ne1$ 的上界。这解释了权重中的减二。

相同计算给出下表，每格为 $D(x,\chi,z)$ 乘上固定非零坐标的重数
$\ell^{1_{x\ne0}+1_{z\ne0}}$。

| 固定的 $x,\chi$ | $z\ne0$ | $z=0$ |
| --- | ---: | ---: |
| $x\ne0,\ \chi\ne1$ | $p\ell^2A_p$ | $p\ell/(\ell A_p-2)$ |
| $x\ne0,\ \chi=1$ | $3p\ell$ | $\ell(p+2)$ |
| $x=0$ | $\ell(p+2)$ | $3\ell+1$ |

第一行之和控制第二行，因为 $\ell A_p\ge5$。加上第三行，
[PrimeTable.lean](../LeanPlayground/A36/Mirror/PrimeTable.lean) 的
`PrimeTable.total_bound` 证明

$$
 p\ell^2 A_p+\frac{p\ell}{\ell A_p-2}+\ell(p+5)+1\le p^3 B_p.
$$

对于 (3)，在每个格子对两特征同时取上界。按非零坐标的位置计数后，
`PrimeTable.env_bound` 给出

$$
 p\ell^2 A_p+4p\ell+2\ell^2+8\ell+1\le \tfrac{11}{10}p^3 .
$$

这些都是有理数不等式。加权界单独代入 $11,13$，其余素数清分母后按 $p-17$
展开成非负系数多项式。共同上界使用 $A_p\le2/3$，按 $p-11$ 展开。
[Prime.lean](../LeanPlayground/A36/Mirror/Prime.lean) 的 `prime_cert`
将两条结论合成 `Cert p (factor p) ∧ Envelope p (11/10)`。

## 4. 高次素数幂 $q=p^e$，$e\ge2$

写 $q=pd$，$d=p^{e-1}$，$U=\varphi(q)=(p-1)d$。这时非单位有 $d$ 个。
证明分为两部分，先处理左右各有至少一个单位的四元组，再对其余四元组降低模数。

### 4.1 最后一层单位群与两个剩余类

在 $R_q$ 中 $d^2=0$，故 $\sigma(t)=1+dt$ 将 $\mathbb F_p$ 的加法变成乘法。
对单位 $a$ 有 $\psi(a)\widehat\psi(av)=\widehat\psi(v)$。Parseval 给出
$|\widehat\psi(v)|^2\le q$ 对所有单位频率成立。
[HigherBasic.lean](../LeanPlayground/A36/Mirror/HigherBasic.lean)
中的 `transform_nonunit_zero` 和 `transform_unit_zero` 还给出两种消失条件。

- 若 $\psi(1+d)\ne1$，则在非单位频率上的变换为零，因为乘 $1+d$ 固定该频率。
- 若 $\psi(1+d)=1$，则 $\psi$ 在平移 $d$ 下不变，故单位频率的变换为零。

若 $x,y,z,w$ 都是单位，`norm_kernel_units` 允许在取模后将四者都换成 $1$。
乘去 $U^4$ 后，需要控制

$$
 \sum_{a,b\in R_q}\chi(a)\chi^{-1}(b)
 \widehat\psi(a+b)\widehat{\psi^{-1}}(a-b).
$$

固定单位 $b$，记 $s=b\bmod p$，按 $r=a\bmod p$ 分组。
若 $\psi(1+d)=1$，则每一项都为零，因为 $a+b$ 和 $a-b$ 不可能同时被 $p$ 整除。
其余情形下，非零组满足 $r,r+s,r-s\ne0$。
将 $a$ 换成 $(1+d)a$ 保持该组不变，比较变换前后的乘法因子得到

$$
 \chi(1+d)=\psi\!\left(\sigma\!\left(\frac r{r+s}-\frac r{r-s}\right)\right).
$$

$\psi\circ\sigma$ 是素数阶群上的非平凡特征，因而单射。若 $r,t$ 都有贡献，
两个分式相等，清分母得 $2s(t-r)(tr+s^2)=0$，所以 $t=r$ 或 $t=-s^2/r$。
每个剩余类恰有 $d$ 个元素，每个求和项模至多 $q$。
[Higher.lean](../LeanPlayground/A36/Mirror/Higher.lean) 的 `higher_sum`
由此给出原双重和的上界 $2qdU$。

### 4.2 对单位数目分类

[HigherPartial.lean](../LeanPlayground/A36/Mirror/HigherPartial.lean)
的 `higher_partial` 处理每侧至少一个单位的情形。

| 四个坐标中的单位数 | 逐点上界 | 四元组数 |
| --- | ---: | ---: |
| $4$ | $2qd/U^3$ | $U^4$ |
| $3$ | $q/U^2$ | $4dU^3$ |
| $2$，左右各一 | $0$ | $4d^2U^2$ |

三个单位时，可让唯一非单位位于左侧。左侧两项的和、差均为单位，故右侧两个变换
的模之积至多 $q$。左右各一时，右侧两个频率恰有一个单位，上一节的两种消失条件
保证至少一个变换为零。表中总和除以 $q^3$ 后为 $6(p-1)/p^2$。

### 4.3 同侧两个非单位时降模

若 $x=px'$、$y=py'$，则 $x',y'$ 在 $R_d$ 中唯一确定。
核中的四个单位记为 $a,b,c,v$。相位 $e_q(L(ax,by,cz,vw))$ 可改写成模 $d$ 的相位，
右侧只用 $z,w$ 的模 $d$ 剩余类。
单位群映射 $U_q\to U_d$ 是满射。若特征在其核上非平凡，沿纤维平均得到零。
否则它可下降为模 $d$ 的特征，四重平均就是模 $d$ 的同型核。

若已有 `Envelope d B`，每个模 $d$ 的右侧坐标有 $p$ 个提升，
因此这部分总量至多 $p^2 d^3 B=q^3 B/p$。
见 [LowerKernel.lean](../LeanPlayground/A36/Mirror/LowerKernel.lean)
的 `lower_partial`。右侧两个非单位时对称处理。两侧都无单位的四元组可能计数两次，
取非负上界时仍有效。这样得到递推

$$
 \mathrm{Envelope}(d,B)\ \Longrightarrow\
 \mathrm{Envelope}\!\left(pd,\frac{6(p-1)}{p^2}+\frac{2B}{p}\right).
$$

[HigherCert.lean](../LeanPlayground/A36/Mirror/HigherCert.lean) 验证
$6(p-1)/p^2+2(11/10)/p\le B_p\le 11/10$ 对每个素数 $p\ge11$ 成立。
从素数阶的共同上界 $11/10$ 开始，归纳中一直保留这个上界，最后一步收紧至 $B_p$。
`higher_cert` 再由 `Envelope.cert` 得到 (2)。这说明常数与指数 $e$ 无关。

## 5. 互素分解与整体界

若 $a,b$ 互素，空间坐标用 $x=bx_a+ax_b$，频率坐标用普通中国剩余定理。
此时 $e_{ab}(xz)=e_a(x_a z_a)e_b(x_b z_b)$。单位群、特征和核也分别分解。
[Product.lean](../LeanPlayground/A36/Mirror/Product.lean) 的 `kernel_crt`
给出核的乘积公式。逐点相乘两个证书的 $h,D,E$ 后，有限求和可分离，
因此 `Cert.mul` 将 `Cert a A` 与 `Cert b B` 合成为 `Cert (a*b) (A*B)`。

把 $n$ 写成 $ab$，其中 $a$ 收集所有 $p\ge11$ 的完整素数幂，$b$ 收集其余素数幂。
对 $a$ 使用 `power_cert` 和 `Cert.mul`。在 $b$ 一侧，
$(x,y)\mapsto (u(x+y),u(x-y))$ 因 $b$ 为奇数且 $u$ 可逆而是双射。
由 Parseval 与 Cauchy，[Plain.lean](../LeanPlayground/A36/Mirror/Plain.lean)
的 `plain_le` 将四线性和控制在 $b^3$ 乘四个输入的均方根之积以内。

这种分法对任意 $f,g$ 有效。具体地，先固定 $b$ 坐标，在 $a$ 坐标上作单位投影。
对所得函数在 $b$ 坐标上取均方根，仍满足第 2 节的特征平方和界，
见 `rms_proj_le`。[Quad.lean](../LeanPlayground/A36/Mirror/Quad.lean)
的 `Cert.slice_le` 和 `Cert.bound` 因而可把两侧估计相乘。
最后 [Assemble.lean](../LeanPlayground/A36/Mirror/Assemble.lean) 的 `assemble`
按不同素因子归纳，配合 `power_cert` 得到式 (1)。

可用 `lake build LeanPlayground.A36.Mirror.Bound` 单独检查这条证明链。
