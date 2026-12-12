# 首轮限制每个坐标的列支撑，会损失多少蒸馏率？

[返回结论表](../README.md) · [模型定义](../LeanPlayground/E17/BoxBasic.lean) · [有限长度最优值](../LeanPlayground/E17/BoxOptimum.lean) · [渐近速率](../LeanPlayground/E17/BoxRate.lean)

从 $n$ 份反对称态 $\alpha_d$ 出发，只对 Alice 第一次局域操作的非零列加一项限制。每个公开结果下，每个输入坐标至多允许 $c$ 个基标签。Alice 可以联合处理全部输入。Bob 的应答和双方的后续操作均可自由选择。这个模型的最优渐近速率满足

$$
D_{d,c}^{\mathrm{box}}=\frac{c-1}{d-1}D_c < D_d,\qquad 2\le c<d.
$$

这里 $D_c$ 和 $D_d$ 都指相应维数的一般双向 LOCC 速率。特别地，$c=2$ 时受限速率为 $1/(d-1)$。一般 $c$ 的等式把受限问题归约到较低维的蒸馏问题。

## 1. 限制加在哪里

记 $[d]=\{0,\ldots,d-1\}$。Alice 使用完备的 Kraus 算子族 $\{A_i\}$。对每个结果 $i$，应当存在 $n$ 个大小为 $c$ 的集合 $S_{i,t}\subseteq[d]$，使得

$$
x\notin S_{i,1}\times\cdots\times S_{i,n}
\quad\Longrightarrow\quad A_i(a,x)=0\quad\text{对所有输出行 }a.
$$

列的编号 $x$ 是完整的输入字串。同一结果的所有行共用一组集合，集合可随结果和坐标改变。集合内的列可以继续为零，也可以含有任意复振幅。$A_i$ 无须分解为各坐标算子的张量积。Bob 得知 $i$ 后选择完备仪器，双方再按全部已知结果选择后续协议。

[BoxBasic](../LeanPlayground/E17/BoxBasic.lean) 的 `BoxLabels` 用逐坐标的单射给这些集合编号，`inside` 判断输入字串是否落在乘积集合内。`Front` 把支撑条件写在 Alice 的首轮算子上。[BoxRun](../LeanPlayground/E17/BoxRun.lean) 的 `FrontRun` 保留同一条件，并把各分支的未归一化输出相加，得到共同寄存器上的输出态。

目标是 $k$ 对 Bell 态，局域输出维数为 $2^k$。输出态 $S$ 的得分为 $2^k\operatorname{Tr}(\Phi_{2^k} S)$。得分协议允许在失败分支记零分，转为完整输出时得分只会增加或保持不变。最后可以追加一次有限的 Bell 平均化，保持首轮限制和 Bell 投影的通过概率，并把操作误差降到该测试的失败概率。因此对给定的 $n,k,\delta$，[BellCriterion](../LeanPlayground/E17/BellCriterion.lean) 的 `frontPrepares_iff` 证明

$$
\text{存在操作误差至多 }\delta\text{ 的受限输出}
\quad\Longleftrightarrow\quad
\text{存在得分至少 }2^k(1-\delta)\text{ 的受限协议}.
$$

## 2. 有限长度的最优得分

记 $U_c(j,k)$ 为从 $j$ 份 $\alpha_c$ 出发、目标为 $k$ 对 Bell 态时一般协议的得分上确界。令 $p=(c-1)/(d-1)$。对任意非负整数 $n,k$，[BoxOptimum](../LeanPlayground/E17/BoxOptimum.lean) 的 `optimum_eq` 给出

$$
\sup\{s\mid \mathrm{Front}(d,c,n,k,s)\}
=\mathbb E\, U_c(J,k),\qquad J\sim\operatorname{Bin}(n,p).
$$

[BoxAverage](../LeanPlayground/E17/BoxAverage.lean) 用递推定义这个二项平均。若还剩 $n$ 个坐标、已有 $j$ 份较低维输入，令 $V_0(j)=U_c(j,k)$，并取

$$
V_{n+1}(j)=pV_n(j+1)+(1-p)V_n(j).
$$

所求的值就是 $V_n(0)$。

**下界来自独立选取子空间。** Alice 把前 $c$ 个符号在 $[d]$ 上循环平移，得到 $d$ 个候选集合。每个符号恰好出现 $c$ 次，故各投影乘以 $1/\sqrt c$ 后组成完备仪器。Bob 投影到相同的集合。对每个平移，双方成功的联合分支为 $(p/d)\alpha_c$。所有平移合计成功概率为 $p$，其余分支丢掉该坐标。详见 [BoxSingle](../LeanPlayground/E17/BoxSingle.lean)。

[BoxAdaptive](../LeanPlayground/E17/BoxAdaptive.lean) 把这些操作并行放进首轮，根据保留数 $J$ 选择后续协议。每个可能的 $j$ 都可以选取得分距 $U_c(j,k)$ 至多 $\varepsilon$ 的协议。平均后的差距仍至多为 $\varepsilon$，所以取上确界时无须假设每个子问题都有最优协议。

**上界允许联合首轮算子。** 固定 Alice 的一个结果，记算子为 $A$。若局域输入维数为 $N$，它在最大混合输入上的权重是 $\|A\|_{\mathrm{HS}}^2/N$。证明始终保留这个因子。在归纳终点，[BoxTwirl](../LeanPlayground/E17/BoxTwirl.lean) 和 [BoxFilter](../LeanPlayground/E17/BoxFilter.lean) 利用循环平移与独立符号变化保持输入态的对称性，把固定滤波器及后续操作扩充为完整协议。因此该结果的总得分至多为其权重乘以对应的 $U_c(j,k)$。

归纳步只看一个受限坐标。设其允许集合为 $S$，其余寄存器的状态为 $R$，局域空间为 $H$。把 $A,B$ 作用于 $\alpha_d\otimes R$ 后，[BoxSplit](../LeanPlayground/E17/BoxSplit.lean) 的 `split` 把输出矩阵精确分成两项。

- 两个标签都在 $S$ 内时，限制双方的列并重新编号，得到作用在 $\alpha_c\otimes R$ 上的分支，系数为 $c(c-1)/(d(d-1))$。
- 一个标签在 $S$ 内、另一个在集合外时，交换项因 Alice 的列支撑条件而消失。对 $x\in S$ 和 $y\notin S$ 求和，每项把双方该坐标的列分别固定为 $x,y$，作用在 $R$ 上，系数为 $1/(d(d-1))$。

[BoxColumns](../LeanPlayground/E17/BoxColumns.lean) 证明两种限制都保持 Bob 仪器的完备性。第一项中 Alice 的平方范数不变，局域输入维数从 $d\dim H$ 变为 $c\dim H$，故相对权重为 $p$。第二项中 Alice 各切片的平方范数之和为原平方范数，Bob 有 $d-c$ 个外部标签，合计相对权重为 $(d-c)/(d-1)=1-p$。

[BoxStep](../LeanPlayground/E17/BoxStep.lean) 先把每条后续评分协议写成输入上的线性测试，再把测试作用在上述分解上。这样即使协议看不到分解中各项的标签，得分上界依然满足同一递推。最后由首轮完备性，所有 Alice 结果的权重之和为一。[BoxConverse](../LeanPlayground/E17/BoxConverse.lean) 的 `Front.average_le` 因而给出 $V_n(0)$ 上界。

## 3. 二元限制下的精确误差

当 $c=2$ 时，每份保留下来的态都是 singlet。若 $j\ge k$，丢弃多余的对即可。若 $j<k$，两方局域补上相同的固定基态，得分为 $2^j$。Bell 测试和部分转置分别给出 $2^k$ 和 $2^j$ 两个上界。[BoxBinary](../LeanPlayground/E17/BoxBinary.lean) 因此得到 $U_2(j,k)=2^{\min(j,k)}$，且每个 $j$ 都能取到这个值。

对 $d>2$，令 $J\sim\operatorname{Bin}(n,1/(d-1))$。[BoxBinaryOpt](../LeanPlayground/E17/BoxBinaryOpt.lean) 的 `binary_greatest` 和 `binary_output` 证明最大得分可以达到。[BellCriterion](../LeanPlayground/E17/BellCriterion.lean) 的 `binary_error` 给出对应的最小操作误差

$$
B_{d,n,k}=\mathbb E\,2^{\min(J,k)},\qquad
\delta_{\min}=1-\frac{B_{d,n,k}}{2^k}.
$$

例如 $d=3,n=2,k=1$ 时，两次都失败的概率为 $1/4$。此时补出的固定乘积态通过 Bell 测试的概率仍有 $1/2$，故最小操作误差为 $1/8$。当 $k\ge n$ 时，恒有 $J\le k$，由 `binary_large` 得到

$$
B_{d,n,k}=\mathbb E\,2^J=\left(\frac d{d-1}\right)^n,\qquad
\delta_{\min}=1-2^{-k}\left(\frac d{d-1}\right)^n.
$$

## 4. 从有限长度反推渐近速率

下界取任意 $0<q<p$。经过独立投影，保留至少 $\lfloor qn\rfloor$ 份 $\alpha_c$ 的概率趋于一。将较低维的蒸馏协议接在这些输入上，令 $q$ 趋近 $p$，得到速率下界 $pD_c$。见 [BoxAchieve](../LeanPlayground/E17/BoxAchieve.lean)。

反方向，若用 $m$ 份 $\alpha_c$ 无法得到误差至多 $\varepsilon$ 的 $k$ 对输出，那么 $j\le m$ 时也无法做到，因为多出的输入可以丢弃。[BoxCap](../LeanPlayground/E17/BoxCap.lean) 和 [BoxReverse](../LeanPlayground/E17/BoxReverse.lean) 由此推出任一受限协议的得分满足

$$
s\le 2^k\bigl(1-\varepsilon\Pr[J\le m]\bigr),\qquad J\sim\operatorname{Bin}(n,p).
$$

所以在 $\varepsilon>0$ 且 $\Pr[J\le m]\ge1/2$ 时，若受限协议能用 $n$ 份 $\alpha_d$ 达到误差 $\varepsilon/4$，则一般协议能用 $m$ 份 $\alpha_c$ 达到误差 $\varepsilon$，输出长度同为 $k$。这就是 `reverse_transfer`。

[BoxTransfer](../LeanPlayground/E17/BoxTransfer.lean) 对每个充分大的 $m$ 取 $n=\lfloor qm\rfloor$，其中 $1<q<1/p$。此时 $\Pr[J\le m]$ 趋于一。若受限速率 $r>pD_c$ 可达，可以再要求 $qr>D_c$，反向转移便使介于 $D_c$ 和 $qr$ 之间的速率在维数 $c$ 可达，产生矛盾。

[BoxOperational](../LeanPlayground/E17/BoxOperational.lean) 证明只截断后续协议的输出就能满足固定长度要求。[BoxRate](../LeanPlayground/E17/BoxRate.lean) 的 `operational_rate` 把两向估计合并为 $D_{d,c}^{\mathrm{box}}=pD_c$，`rate_lt` 再用 [严格单调性](../LeanPlayground/E17/Strict.lean) $(c-1)D_c<(d-1)D_d$ 证明首轮限制导致严格的速率损失。

## 5. 允许多个乘积集合之间保持相干

在二元情形，令 Alice 每个首轮算子的非零列可以落在 $M(n)$ 个乘积集合的并内，每个集合形如 $S_1\times\cdots\times S_n$，其中 $|S_i|=2$。同一个列可以落在多个集合里。Alice 不必测量或公开它属于哪个集合。$M(n)$ 限制一个算子的支撑，与首轮的结果总数无关。

[BoxPartition](../LeanPlayground/E17/BoxPartition.lean) 给每个非零矩阵元分配一个覆盖它的集合，将算子拆成 $A=\sum_t C_t$，且 $\sum_t\|C_t\|_{\rm HS}^2=\|A\|_{\rm HS}^2$。对固定的后续协议，把 Bell 测试拉回输入，得到关于 $A$ 的半正定二次型 $Q$。[BoxCauchy](../LeanPlayground/E17/BoxCauchy.lean) 从 $Q(C_t-C_u)\ge0$ 求和得到

$$
Q(A)\le M(n)\sum_t Q(C_t).
$$

各项分别适用第 2 节的单结果上界。于是 [BoxCover](../LeanPlayground/E17/BoxCover.lean) 证明了 $2^k(1-\delta)\le M(n) B_{d,n,k}$。若 $r>p=1/(d-1)$，在 $1<b<\min(2,r/p)$ 中任选一个 $b$，就有

$$
2^{\min(j,k)}\le (2/b)^k b^j,\qquad
a=(1+p(b-1))b^{-r}<1.
$$

这里用到 $\ln(1+p(b-1))\le p(b-1)<r(1-1/b)\le r\ln b$。把第一式对 $J$ 取二项平均，得到对任意 $k\ge rn$ 成立的界

$$
1-\delta\le M(n)a^n.
$$

[BoxTail](../LeanPlayground/E17/BoxTail.lean) 和 [BoxCoverRate](../LeanPlayground/E17/BoxCoverRate.lean) 将这一估计用于固定长度速率。若 $M(n)\ge1$ 且对每个 $0<a<1$ 都有 $M(n)a^n\to0$，则速率仍恰为 $1/(d-1)$。特别地，多项式数量的覆盖集合也无法提高速率。如果目标速率严格超过该值且误差始终低于某个固定的 $\delta<1$，所需的覆盖数就必须至少按 $(1-\delta)a^{-n}$ 增长。

一般协议可以在第一轮保留全部输入列。例如 Alice 先执行恒等操作就能超出这类覆盖限制。因此这条必要条件本身无法给出一般双向 LOCC 的精确速率。
