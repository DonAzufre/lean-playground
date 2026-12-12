# 补充研究笔记 · 带量子侧信息的相干压缩

**验证范围**　下面给出一个纸面推导。第 1 至第 4 节的速率转移尚未形式化，统一记为 `Transition`。第 5 节的数值推论由 Lean 在此前提下证明。主定理 [E17.bounds](../LeanPlayground/E17/ResultsSummary.lean) 不导入本文件对应的计算模块。这里的数值单独列出，便于复核这条尚未接通的路线。

目标是用少量初始 Bell 对让 Bob 更有把握地选中一个同时含有两个端点的子空间。思路与 [Horodecki、Oppenheim、Winter 的量子态合并](https://arxiv.org/abs/quant-ph/0512247) 有关。为明确公开消息、辅助态的实际消耗和保留的相干性，下面直接构造特定输入所需的压缩。

## 1. 待验证的转移式

令 $2\le k<d$，$m=d-1$，$p=(k-1)/m$，$0<r<(m-1)/m$，定义

$$
P=\left(\sqrt{p(1-r)}+\sqrt{(1-p)r}\right)^2,\qquad
c=h_2(r)+r\log_2(m-1).
$$

这里 $h_2$ 为二元熵。需要证明的关系是

$$
D_d\ \ge\ P D_k-c .
\tag{1}
$$

## 2. 保留无序边两个方向的相干性

把 $\alpha_d$ 写成所有无序边的均匀混合。每条边的纯态为 $(|x,y\rangle-|y,x\rangle)/\sqrt2$。Alice 在本地按自己的符号 $x$ 相干制备辅助系统 $C$，其状态为

$$
|\phi_x\rangle=\sqrt{\gamma}|\ast\rangle+\sqrt{1-\gamma}|x\rangle,
\qquad \gamma=1-\frac{mr}{m-1}.
$$

这里没有测量 $x$。先假设可以把 $C$ 理想地送给 Bob。对固定 $y$，Bob 有 $m$ 个候选 $x\ne y$。令 $\mathcal T_y$ 为所有含 $y$ 的 $k$ 元子集，$B=\binom{m}{k-1}$。把输出放在所有 $k$ 元子集共用的正交基上，定义

$$
|\psi_{x|y}\rangle=\frac1{\sqrt B}\sum_{T\in\mathcal T_y}
 \left(\sqrt{1-r}+\sqrt r\,
 \frac{\mathbf 1_{\{x\in T\}}-p}{\sqrt{p(1-p)}}\right)|T\rangle .
$$

对均匀的 $T\in\mathcal T_y$，标准化指示函数的均值是零，方差是一。任意两个不同候选的标准化指示函数内积为 $-1/(m-1)$，由不放回抽样的两点概率 $(k-1)(k-2)/(m(m-1))$ 可得。故上述向量的 Gram 矩阵与 $\{\phi_x:x\ne y\}$ 完全相同。Bob 可以由 $y$ 相干控制局域等距映射 $\phi_x\mapsto\psi_{x|y}$，其余空间用辅助维数补全。映射在有效子空间上没有留下标记候选方向的环境。

Bob 测量并只公布 $T$。他保留 $y$，不公布 $y$ 或 $T\setminus\{y\}$。Alice 验证 $x\in T$。每个成功分支上，两个方向的振幅相同，且与 $T$ 内选中的边无关。给定 $T$ 和成功标记，双方恰好得到一份可通过公开重标记恢复的 $\alpha_k$。对每条边求和，成功概率正是 $P$。

## 3. 用有限局域操作模拟理想传送

考虑 $n$ 份并把原始输入纯化。制备全部 $C$ 后，把纯态写为

$$
|\Psi\rangle=\sum_y\sqrt{p_y}|y\rangle_B|\Psi_y\rangle_{CR}.
$$

此处 $y$ 为整串标签，$R$ 包括 Alice 的原始系统及纯化环境。固定 $y$ 后，$C$ 的条件约化态 $\tau_y$ 是乘积态。单坐标的态是 $m$ 个 $\phi_x$ 的等权混合，其非零谱由 Gram 矩阵给出，分别为 $1-r$ 及 $m-1$ 个 $r/(m-1)$。熵为 $c$，且谱与 $y$ 无关。

取任意 $\eta>0$。对每个 $y$ 选取谱投影 $\Pi_y$，保留特征值至少 $2^{-n(c+\eta)}$ 的向量。秩至多 $R_n=2^{n(c+\eta)}$。尾重至多 $\epsilon_n\to0$，因为对非零谱按其概率抽样时，每份负对数特征值的均值是 $c$、方差有限，可用切比雪夫不等式。$\Pi_y$ 只用于构造 Bob 的解码与误差分析，Alice 无需获知 $y$。

共享维数 $K=2^{\lceil n(c+2\eta)\rceil}$ 的 Bell 态。令 $s$ 遍历所有 $K\times\dim C$ 的独立正负号矩阵，矩阵总数为 $N_s$。Alice 在 $C$ 和自己一半的 Bell 寄存器上使用行向量

$$
A_s=\frac1{\sqrt{N_s}}\sum_{j,i}s_{ji}\langle i|_C\langle j|_{A'} .
$$

符号列两两正交给出 $\sum_s A_s^\dagger A_s=I$。公开 $s$ 后，Bob 的辅助系统上得到的未归一化线性映射是 $M_s/\sqrt{N_s}$，其中 $M_s=s/\sqrt K$。接下来的期望均按**均匀的矩阵计数**取值。物理分支概率已经包含在未归一化向量的范数内。

对每个 $y$，写 $G=\Pi_y M_s^\dagger M_s\Pi_y$。由极分解 $M_s\Pi_y=U\sqrt G$，由于 $K\ge\operatorname{rank}\Pi_y$，可在核上补全 $U$，使之在整个典型子空间上为等距。Bob 取一个解码等距 $W_{s,y}$，在 $U$ 的像上满足 $W_{s,y}U=\mathrm{id}$，输出辅助环境固定为同一个零态。必要时扩大输出维数。整个操作受 $y$ 相干控制。

记 $\Delta=M_s^\dagger M_s-I$。对任意实对称投影 $\Pi$，独立符号的四阶矩给出

$$
\mathbb E_s[\Delta\Pi\Delta]
=\frac{(\operatorname{Tr}\Pi)I+\Pi-2\operatorname{diag}(\Pi)}{K}
\preceq\frac{\operatorname{rank}\Pi+1}{K}I .
$$

这里 $\operatorname{diag}(\Pi)$ 表示只保留对角元。展开时不同行的中心化项相互抵消，同一行只有配对下标有贡献，四个下标全相同时须扣除两次重复计数。$\phi_x$ 均为实向量，谱投影也可取实矩阵。

由 $(\sqrt\lambda-1)^2\le(\lambda-1)^2$，典型部分的解码均方误差至多 $(R_n+1)/K$。尾部由 $\mathbb E_s M_s^\dagger M_s=I$ 与三角不等式给出均方根误差至多 $2\sqrt{\epsilon_n}$。不同 $y$ 的原始寄存器正交，于是相对于理想传送的整个纯化，均方根误差至多

$$
\sqrt{(R_n+1)/K}+2\sqrt{\epsilon_n}\longrightarrow0 .
$$

公开记录也可保留。对实际分支向量 $u_s$ 与理想向量 $v$ 使用
$\|u_su_s^\dagger-vv^\dagger\|_1\le(\|u_s\|+\|v\|)\|u_s-v\|$，
再按均匀计数用 Cauchy–Schwarz。由 $\mathbb E\|u_s\|^2=\|v\|^2=1$，带记录的实际态与理想态附加独立均匀记录的迹距离趋零。因而后续局域操作不会放大此误差。这里消耗的初始 Bell 对数是 $\lceil n(c+2\eta)\rceil$，不需要额外催化态。

## 4. 初始 Bell 对来自同一输入

取 $0<s<D_d$、$0<t<D_k$。先用约 $n(c+2\eta)/s$ 份额外的 $\alpha_d$ 制备辅助 Bell 对，向上取整以覆盖所需长度。理想传送下成功数服从二项分布，要求保留 $\lfloor n(P-\delta)\rfloor$ 份。成功数不足、制备误差、传送误差与末端蒸馏误差之和趋零。由迹距离收缩，制备的近似 Bell 对也可使用。

总输入长度取 $n+\lceil\lceil n(c+2\eta)\rceil/s\rceil$，相邻项差有界，任意长度可丢弃有界余数。取严格更小的目标速率吸收取整，得到 $D_d\ge(P-\delta)t/(1+(c+2\eta)/s)$。令 $\delta,\eta\downarrow0$ 与 $s\uparrow D_d,t\uparrow D_k$。由已证的 $D_d>0$ 即得式 (1)。

## 5. Lean 已核对的条件推论

[MergeImplication](../LeanPlayground/E17/MergeImplication.lean) 中的 `of_transition` 以式 (1) 为显式参数，证明

$$
\text{式 (1) 对指定范围成立}\quad\Longrightarrow\quad
D_3>0.5255,\qquad L>1.0836 .
$$

计算从 $D_2=1$ 依次经过维数 $3,5,9,18,37,77,169,371,829$。每一步取 $r=(d-2)/2^w$，指数依次为 $8,13,17,21,24,28,32,35,39$。平方根向下取有理数，熵向上估计。具体地，若 $z\ge1$ 且 $z^8(1-r)\ge1$，则 $-\ln(1-r)\le8(z-1)$。[EntropyEstimate](../LeanPlayground/E17/EntropyEstimate.lean) 用这个不等式和 $\ln2>0.69314718$ 控制取整方向。

单独运行 `bash scripts/e17/check-compression.sh` 可以核对数值推论。`Transition` 是这个定理的前提，公理审计不会消去它。端到端的无条件数值界仍以[结论表](../README.md)为准。
