# 带量子侧信息的相干压缩

[结论表](../README.md) · [转移定理](../LeanPlayground/E17/MergeTransition.lean) · [固定长度速率](../LeanPlayground/E17/MergeBounds.lean) · [独立复核](../checks/E17Compression.lean)

## 1. 一份高维输入能保留多少低维输入

令 $2\le k<d$，$m=d-1$，$p=(k-1)/m$，$0<r<(m-1)/m$。定义

$$
P=\left(\sqrt{p(1-r)}+\sqrt{(1-p)r}\right)^2,\qquad
c=h_2(r)+r\log_2(m-1).
$$

Lean 定理 `E17.compression_transfer` 证明了双向 LOCC 下的无条件不等式

$$
D_d \ge P D_k-c.
$$

$P$ 是理想测量的成功概率。$c$ 是为模拟这次测量每份输入所需的渐近辅助纠缠成本。思路与 [Horodecki、Oppenheim、Winter 的量子态合并](https://arxiv.org/abs/quant-ph/0512247) 有关。这里直接构造有限测量树和误差界，不调用一般态合并定理。

## 2. 保留两种端点方向之间的相干性

$\alpha_d$ 是所有无序边的均匀混合。每条边的纯态为 $(|x,y\rangle-|y,x\rangle)/\sqrt2$。Alice 按自己持有的符号 $x$ 相干制备

$$
|\phi_x\rangle=\sqrt{\gamma}|\ast\rangle+\sqrt{1-\gamma}|x\rangle,\qquad
\gamma=1-\frac{mr}{m-1}.
$$

Bob 的符号为 $y$，他面对 $m$ 个可能的 $x\ne y$。用排列 $\tau$ 的前 $k$ 个符号组成集合 $T_\tau=\{i:\tau(i)<k\}$。每个集合以相同重数出现。记 $B=d!\,k/d$，理想输出振幅为

$$
\psi_{x|y}(\tau)=\frac{\mathbf1_{\{y\in T_\tau\}}}{\sqrt B}
\left(\sqrt{1-r}+\sqrt r\,
\frac{\mathbf1_{\{x\in T_\tau\}}-p}{\sqrt{p(1-p)}}\right).
$$

对均匀的含 $y$ 标签，标准化指示函数均值为零，方差为一。两个不同候选之间的相关系数为 $-1/(m-1)$。由此两个向量族的 Gram 矩阵都具有对角元 $1$ 和非对角元 $\gamma$。[MergeSignal](../LeanPlayground/E17/MergeSignal.lean) 通过排列对称性与行和验证这个等式。[MergeGram](../LeanPlayground/E17/MergeGram.lean) 构造部分等距映射 $W_y\phi_x=\psi_{x|y}$。Bob 的操作可以由 $y$ 相干控制，无需公布 $y$。

Bob 公布 $\tau$，双方投影到 $T_\tau$。成功时两个方向的振幅相同，且与集合内选中的边无关。重标记后恰为 $\alpha_k$。每个标签对应的未归一化成功权重为 $P/d!$。失败时丢弃本对，先前保存的寄存器不受影响。见 [MergeTrial](../LeanPlayground/E17/MergeTrial.lean) 和 [MergeCollect](../LeanPlayground/E17/MergeCollect.lean)。这一步的理想协议还要通过下一节实现。

## 3. 有限轮局域操作怎样模拟传送

### 典型投影

固定 $y$，令 $X$ 为 $m$ 个候选向量 $\phi_x$ 组成的列矩阵。$X^\mathsf{T}X$ 在常数子空间和正交补上的特征值分别为 $m(1-r)$ 与 $mr/(m-1)$。对应的两个投影在每个候选上保留的平方范数为 $1-r$ 与 $r$，迹为 $1$ 与 $d-2$。

对 $n$ 份输入，以二元串 $b$ 标记每个坐标选用哪个投影。若 $b$ 有 $j$ 个真位，其权重和秩为
$$
q_b=r^j(1-r)^{n-j},\qquad C_b=(d-2)^j.
$$

任取 $z>c$、$\delta>0$，令 $K=2^{\lceil zn\rceil}$。当 $n$ 充分大时，存在一组标记 $S$ 同时满足
$$
\sum_{b\notin S}q_b\le\delta,\qquad
\sum_{b\in S}C_b\le\delta K.
$$

[MergeTypical](../LeanPlayground/E17/MergeTypical.lean) 对 $\ln(C_b/q_b)$ 使用二阶矩估计，其均值是 $nc\ln 2$。[MergeTensor](../LeanPlayground/E17/MergeTensor.lean) 与 [MergeCode](../LeanPlayground/E17/MergeCode.lean) 构造按 Bob 的整串标签选取的投影 $\Pi$。前一个界给出每个允许的输入向量 $v=\bigotimes_i\phi_{x_i}$ 的误差 $\|v-\Pi v\|^2\le\delta$，后一个界给出 $\|\Pi\|_F^2\le\delta K$。证明同时检查了输入密度矩阵所有非零矩阵元的两端。

### 随机符号与收缩解码

先供应 $\lceil zn\rceil$ 对 Bell 态。令 $s$ 遍历所有 $K$ 行、列数等于辅助消息维数的正负号矩阵，共 $N$ 个，$M_s=s/\sqrt K$。Alice 在消息和自己一半的 Bell 寄存器上使用振幅 $s_{ji}/\sqrt N$，公布 $s$。不同位置的符号列正交，保证局域测量完备。Bob 得到未归一化的 $M_s v/\sqrt N$。下文平均指对符号矩阵均匀计数，物理分支概率已包含在振幅中。

令 $A=M_s\Pi$。Bob 使用
$$
U=(I+A^\mathsf{T}A)^{-1}2A^\mathsf{T}.
$$
[MergeDecoder](../LeanPlayground/E17/MergeDecoder.lean) 用线性方程和平方和证明 $U$ 是收缩映射，且
$$
\|UM_s v-v\|^2\le4\left(
\|v-\Pi v\|^2+\|M_s(v-\Pi v)\|^2+
\|\Pi(M_s^\mathsf{T}M_s-I)\Pi v\|^2\right).
$$

[MergeSketch](../LeanPlayground/E17/MergeSketch.lean) 展开独立符号的二阶与四阶矩。右端括号内三项的平均分别至多为 $\delta,\delta,2\delta$。随后作用 $\bigotimes_i W_{y_i}$，均方误差仍至多 $16\delta$。对收缩算子 $B$，用 $I-B^\mathsf{T}B$ 的 Gram 分解补全额外失败行。[MergePhysical](../LeanPlayground/E17/MergePhysical.lean) 验证两方测量的完备性和每个保留分支的输出。

### 误差怎样传到最终的 Bell 测试

固定理想分支的后续操作树。其归一化得分是一个 $0\le E\le I$ 的测试。对正输入 $R$，写 $R_u=\operatorname{diag}(u)R\operatorname{diag}(u)$。设 $u,v$ 分别为实际、理想的实振幅，对 $0<\eta\le1$ 配方给出

$$
\operatorname{Tr}(E R_u)\ge (1-\eta)\operatorname{Tr}(E R_v)
-\eta^{-1}\sum_x R_{xx}(u_x-v_x)^2.
$$

若后续协议使用 $j$ 份 $\alpha_k$，目标为 $\ell$ 对 Bell 态，未归一化得分为 $s$，令 $w=\Pr[\operatorname{Bin}(n,P)\ge j]$。[MergeBlock](../LeanPlayground/E17/MergeBlock.lean) 的 `compressed_block` 构造实际树，其得分至少为
$$
(1-\eta)ws-2^\ell\,16\delta/\eta.
$$

取 $j=\lfloor qn\rfloor$，其中 $0<q<P$，则 $w\to1$。给定 $0<\varepsilon\le1$，取 $\eta=\varepsilon/8$ 与 $\delta=\eta^2/16$，后续协议误差至多 $\varepsilon/2$ 时，充分长的辅助协议总误差至多 $\varepsilon$。

## 4. 由同一来源支付辅助成本

[MergeSeed](../LeanPlayground/E17/MergeSeed.lean) 证明可用先蒸馏的近似 Bell 对替换理想辅助态，并控制对最终测试的影响。取 $s<D_d$ 和 $t<D_k$ 为正的可达速率。对总输入长度 $N$，分出 $\lfloor\alpha N\rfloor$ 份进行压缩，余下的先用于供应 Bell 对。只要 $z\alpha<s(1-\alpha)$，充分大的每个 $N$ 都能支付取整后的成本。成功收集 $q$ 比例的低维输入后，可达任意严格小于 $\alpha qt$ 的速率。

[MergeRate](../LeanPlayground/E17/MergeRate.lean) 用反证法选择这些参数。若 $D_d<PD_k-c$，可选 $q<P$、$t<D_k$、$z>c$ 满足 $D_d+z<qt$，再选 $D_d/(qt)<\alpha<D_d/(D_d+z)$ 以及足够大的可达 $s<D_d$。这样得到严格超过 $D_d$ 的可达速率，矛盾。Lean 中取可达速率时直接使用上确界性质，无需假定端点可达。

## 5. 数值与有限维间隔

[MergeNumerics](../LeanPlayground/E17/MergeNumerics.lean) 从 $D_2=1$ 出发，沿以下维数作 20 次转移。

$$
\begin{aligned}
2&\to3\to5\to9\to17\to34\to70\to145\to303\to636\\
&\to1338\to2822\to5967\to12660\to27048\to58657\\
&\to131585\to319035\to926624\to4334933\to137619828 .
\end{aligned}
$$

每一步都把平方根向下取有理数，并用指数函数前六项和验证对数的上界。第一步取 $r=0.0038444960568841304$。[MergeBounds](../LeanPlayground/E17/MergeBounds.lean) 将已证的 `transition` 代入有理数证书，得到 $D_3>0.5255045858$ 与 $L>1.0838687468$。从三维单独转移到四维的证书给出 $D_4>0.3546815935$，详见[四维区间](E17-dimension-four.md)。较短的九步证书也保留在 [MergeImplication](../LeanPlayground/E17/MergeImplication.lean)。

[MergeGap](../LeanPlayground/E17/MergeGap.lean) 另取 $m=d-1$，从维数 $2d-1$ 转移到 $d$，此时 $p=1/2$。令 $r=[20m(1+\ln m)]^{-2}$。用 $D_d\ge1/m$ 比较收益与熵成本，得到

$$
L\ \ge\ 2m D_{2d-1}\ >\ mD_d+\frac{1}{30m(1+\ln m)}.
$$

这是与极限之间距离的下界。它不提供由有限维计算控制剩余误差的上界。

[压缩链与极限](E17-chains.md) 进一步证明每个 $d\ge3$ 都有 $D_d>1.0838687468/(d-13/14)$，并给出任意压缩链的缩放收益上界。
