# 有限轮 LOCC 如何超过逐份筛选

[结论表](../README.md) · [形式化范围](E17.md) · [三维入口](../LeanPlayground/E17/SteerResult.lean) · [四维入口](../LeanPlayground/E17/WeakResult.lean) · [一般维数](../LeanPlayground/E17/Strict.lean)

## 1. 先算总投入

协议先在大量辅助输入上做普通投影，储备全部批次需要的 Bell 对，再用这些 Bell 对控制各批数据的弱测量。若储备或最终产出不足，就走失败分支。两个事件的总概率可随批次数趋于零。

| 局域维数 | 每批数据份数 $N$ | 辅助寄存器维数 | 每批所需 Bell 对 | 每批另计的输入 | 数据阶段期望产出 | 汇集时采用的目标 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 5461 | $1+3N=2^{14}$ | 14 | 29 | $N/2+\sqrt{N/6}\approx2760.669$ | 2760 |
| 4 | 4095 | $1+N=2^{12}$ | 12 | 37 | $(N+\sqrt N)/3\approx1386.331$ | 1386 |

因此两个比值分别为 $2760/(5461+29)=92/183$ 和 $1386/(4095+37)=693/2066$。这些数字针对许多批次共同汇集的产量。下文给出期望、辅助成本和概率估计的来由。

## 2. 共有的弱测量

取有限非空指标集 $I$ 和标签集 $J=\{\varnothing\}\cup I$。输入数据的局域基标签记为 $x,y$。共享一个维数 $|J|$ 的标准最大纠缠态。令

$$
a_0=1/\sqrt2,\qquad a=1/\sqrt{2|I|},\qquad
a_\varnothing=a_0,\quad a_i=a\quad(i\in I).
$$

Alice 的符号函数 $q_i(x)$ 取 $\pm1$，参考坐标 $q_\varnothing=1$。取 $M=2^{|I|}$ 个符号串 $h$，约定 $h_\varnothing=1$。Alice 公布 $j\in J$ 与 $h$，$p_j$ 交换 $j$ 和参考坐标。将辅助标签 $t$ 消去、保留数据 $x$ 的局域 Kraus 振幅为

$$
A_{j,h}(t,x)=a_{p_j(t)}q_{p_j(t)}(x)h_{p_j(t)}/\sqrt M .
$$

符号列正交，且对每个 $t$ 有 $\sum_j a_{p_j(t)}^2=1$，故仪器完备。Bob 使用依赖 $y$ 的实数列 $B_g(u,y)$，满足

$$
\sum_g B_g(u,y)B_g(v,y)=m\,\delta_{uv}.
$$

他用 $h_{p_j(t)}B_g(p_j(t),y)/\sqrt m$ 消去标签 $t$ 并公布 $g$。与初始最大纠缠态收缩后，两方相同的符号抵消。合计所有 $(j,h)$，每个 $g$ 在输入基上作用的对角振幅为

$$
m^{-1/2}\left(a_0B_g(\varnothing,y)+a\sum_{i\in I}q_i(x)B_g(i,y)\right).
$$

[WeakCompress](../LeanPlayground/E17/WeakCompress.lean) 证明收缩恒等式。[WeakMeasure](../LeanPlayground/E17/WeakMeasure.lean) 和 [Steer](../LeanPlayground/E17/Steer.lean) 证明局域完备性与协议树上的等式。辅助寄存器在这一步被消耗。

## 3. 三维的坐标选择

取 $I=[N]\times\{0,1,2\}$，$q_{i,k}(x)=2[\,k=x_i\,]-1$。每个位置 Bob 公布一个拟删去的符号 $j$ 和一个符号位 $t$，记 $\sigma_t=(-1)^t$。给定他的局域标签 $y$，仅 $j\ne y$ 的四种结果活跃。令 $s$ 为剩下的第三个符号。

单坐标列 $D_{j,t}(k,y)$ 在 $k=y$ 处取 $\sigma_t$。若 $t$ 等于命题 $j+1\equiv y\pmod 3$ 的布尔值，其余两项在 $k=s$ 处为 $\sqrt2$、在 $k=j$ 处为零。否则在 $k=s$ 处为零、在 $k=j$ 处为 $-\sqrt2$。非活跃行全为零。各列和为零，内积为 $4\delta_{kl}$。

对所有位置同时活跃的结果 $g$，取 $B_g(\varnothing,y)=1$，$B_g((i,k),y)=D_{g_i}(k,y_i)$。其余行置零，得到 $m=4^N$。当 $x_i\ne y_i$ 时，

$$
\sum_k q_{i,k}(x)D_{g_i}(k,y_i)
=\sqrt2(-1)^{b_i}-\sigma_{t_i},\qquad b_i=[\,j_i=x_i\,].
$$

Alice 检查自己是否也落在 Bob 保留的二维空间内。$b_i=0$ 时该位置保留一个 singlet。对保留边的两个方向，振幅完全相同，叠加的相对符号得以保存。$b_i=1$ 时双方丢掉该位置。代码对整个条件混合态操作，没有让协议访问未观测的边标签。

设 $g$ 为所有公布值，$b$ 为检查结果。分支权重与产量为

$$
p(g,b)=4^{-N}3^{-N}
\left(a_0+a\sum_i(\sqrt2(-1)^{b_i}-\sigma_{t_i})\right)^2,
\qquad Y=\sum_i[\,b_i=0\,].
$$

将平方展开，均匀符号的一阶和三阶矩为零，二阶交叉项仅在两指标相同时保留。于是 $\sum p=1$，$\sum pY=N/2+\sqrt{N/6}$。同一批内各位置的成功事件一般相关。

[SteerLocal](../LeanPlayground/E17/SteerLocal.lean) 和 [SteerOrtho](../LeanPlayground/E17/SteerOrtho.lean) 给出列恒等式。[SteerMix](../LeanPlayground/E17/SteerMix.lean) 和 [SteerRead](../LeanPlayground/E17/SteerRead.lean) 推导条件态与实际读出。[SteerLaw](../LeanPlayground/E17/SteerLaw.lean) 计算期望。

## 4. 四维的选位测量

把四个基符号写成两位二进制数。六条无序边按异或差分分成三组，每组两条。三组等概率，分别对应第一位相同、第二位相同、两位都不同。记标签为 $e_i=0,1,2$，令 $s_i=1$ 当且仅当第一位相同，其余为 $-1$。

取 $I=[N]$。两方在第 $i$ 个坐标使用第一位的正负号。Bob 读出符号串 $g_i=\pm1$，其条件概率为

$$
2^{-N}\left(a_0+a\sum_i g_i s_i\right)^2.
$$

由符号正交性，$\mathbb E[g_i\mid e]=s_i/\sqrt N$。若 $g_i=1$，双方测第一位，否则测第二位。结果相同就保留另一位，它恰为 singlet。于是每个位置的成功概率为 $(1+1/\sqrt N)/3$。

[Sectors](../LeanPlayground/E17/Sectors.lean) 逐项验证差分分解。[WeakRead](../LeanPlayground/E17/WeakRead.lean) 对实际读出的位做条件分支。[WeakLaw](../LeanPlayground/E17/WeakLaw.lean) 和 [WeakBlock](../LeanPlayground/E17/WeakBlock.lean) 将期望接到协议。

## 5. 消除辅助资源和随机长度

普通删除从 $\alpha_{d+1}$ 以 $(d-1)/d$ 的概率给出 $\alpha_d$。三维方案对 $29b$ 份先做普通删除，目标是 $14b$ 个 singlet，低于均值 $14.5b$。四维方案对 $37b$ 份先保留 $\lfloor49b/2\rfloor$ 份三维输入，再从中制备 $12b$ 个 singlet。两个目标都严格低于相应均值。

[BatchTrials](../LeanPlayground/E17/BatchTrials.lean) 以二阶矩控制独立批次的总产量。[WeakRepeat](../LeanPlayground/E17/WeakRepeat.lean) 对任意后续协议归纳，保留多出的 singlet，最后截取目标数量。[ThreeGain](../LeanPlayground/E17/ThreeGain.lean) 与 [Seed](../LeanPlayground/E17/Seed.lean) 结算储备成本。[FourGain](../LeanPlayground/E17/FourGain.lean) 处理非整批输入，丢弃的有界余数不改变速率上确界。

## 6. 推广到每个相邻维度

对 $\alpha_{d+1}\to\alpha_d$，取 $|I|=(d+1)N$。Bob 的每个结果由待删符号 $j$ 和两个符号位 $t,t'$ 组成。若 $j=y$，整行取零。否则在 $k=y$ 处取 $\sigma_{t'}$，其余位置取

$$
D(k,y)=\frac{1-d[\,k=j\,]+\sigma_t}{\sqrt d}.
$$

[局部列检查](../LeanPlayground/E17/LiftLocal.lean) 和 [全块检查](../LeanPlayground/E17/LiftOrtho.lean) 给出完备性。两个方向的共同振幅保证命中后保留的是 $\alpha_d$。[LiftLaw.prob_gain](../LeanPlayground/E17/LiftLaw.lean) 给出

$$
\mathbb E Y\ \ge\ N\frac{d-1}{d}+\frac{\sqrt N}{d+1}-1 .
$$

[块长选择](../LeanPlayground/E17/LiftSize.lean) 取 $A=3^{d-1}$，$t=(d+1)(4A+1)+4$，$N=2^{2t}$，$k=4t$。这样 $1+(d+1)N\le2^k$，逐次普通删除足以从每批额外的 $Ak$ 份输入渐近提供所需的 $k$ 个 singlet。并且 $\mathbb E Y>(N+Ak)(d-1)/d$。

[速率转移](../LeanPlayground/E17/LiftTransfer.lean) 允许将任意后续蒸馏协议接在保留的 $\alpha_d$ 上，得到 $dD_{d+1}>(d-1)D_d$。因此每个有限维度都严格低于上确界。这里的巨大块长用于存在性证明，没有对实验可行性或最优块长作出保证。
