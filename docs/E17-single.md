# 一份反对称态能多接近 Bell 态？

[结论表](../README.md) · [单份最优值](../LeanPlayground/E17/SingleCopy.lean) · [操作误差](../LeanPlayground/E17/BellCriterion.lean) · [独立检查](../checks/E17.lean)

令 $d\ge2$，目标为 $k\ge1$ 对 Bell 态，记 $m=2^k$。从**一份** $\alpha_d$ 出发，任意有限轮双向 LOCC 的最优 Bell 测试通过概率和最小迹距离分别为

$$
F_{\max}=\frac{d}{(d-1)m},\qquad
\delta_{\min}=1-\frac{d}{(d-1)m}.
$$

有限协议能取到这两个端点。可达输出态的闭包也有同一最小误差。即使放宽到任意有限完备的乘积 Kraus 算子族，最优通过概率仍相同。

| 输入 | 目标 | 最高通过概率 | 最小迹距离 |
| --- | --- | --- | --- |
| 一份 $\alpha_2$ | 一对 Bell 态 | $1$ | $0$ |
| 一份 $\alpha_3$ | 一对 Bell 态 | $3/4$ | $1/4$ |
| 一份 $\alpha_4$ | 一对 Bell 态 | $2/3$ | $1/3$ |
| 一份 $\alpha_3$ | 两对 Bell 态 | $3/8$ | $5/8$ |

## 上界来自每个输出行的振幅

把协议按完整通信记录展开为 $A_i\otimes B_i$，并保留所有失败分支。对其中一个算子对 $A,B$，记 $T=(A\otimes B)\alpha_d(A\otimes B)^\dagger$，令 $a_j,b_j$ 为两方的第 $j$ 行。直接代入反对称投影有

$$
d(d-1)T_{jj,jj}
=\|a_j\|^2\|b_j\|^2-|\langle a_j,b_j\rangle|^2
\le \|a_j\|^2\|b_j\|^2.
$$

由 $T\succeq0$，每个 $|T_{jj,ll}|$ 都不超过相应两个对角元的几何平均。记未归一化 Bell 得分为 $s(T)=m\operatorname{Tr}(\Phi_m T)$。求和并用柯西不等式得到

$$
d(d-1)s(T)\le\left(\sum_j\|a_j\|\|b_j\|\right)^2
\le \operatorname{Tr}(A^\dagger A)\operatorname{Tr}(B^\dagger B).
$$

由完备性，各分支最右端之和等于 $d^2$，故总得分至多 $d/(d-1)$。[ProductDiagonal](../LeanPlayground/E17/ProductDiagonal.lean)、[ProductLeaf](../LeanPlayground/E17/ProductLeaf.lean) 和 [ProductPack](../LeanPlayground/E17/ProductPack.lean) 实际证明了更一般的多份情形，其条件是 Alice 的每行能跨输入副本分解为乘积。单份输入自动满足这一条件。允许联合处理多份输入后，任意行向量未必还能这样分解。

## 达到上界的双向协议

$d>2$ 时，按[首轮二元子空间协议](E17-box.md)投影。双方以 $p=1/(d-1)$ 的概率获得一对 Bell 态。成功后把输出嵌入 $m$ 维，得分为 $2$。失败时双方写入相同的固定基标签，得分为 $1$。总得分为 $2p+(1-p)=d/(d-1)$。$d=2$ 时输入本身局域等价于一对 Bell 态，可直接嵌入。这里的 $F$ 是完整输出态的测试通过率，包含失败分支的贡献。

## 为什么最小迹距离恰好是测试的失败概率

这一步适用于任意输入长度。记 $P=\Phi_m$，对输出 $S$ 令 $F=\operatorname{Tr}(PS)$。单独使用测试 $P$，就知道操作误差至少为 $1-F$。Alice 还可均匀抽取一个带独立正负号的循环移位 $U$，公开选择后双方分别作用 $U,\overline U$。有限平均后的输出 $S'$ 满足

$$
S'P=PSP=FP,\qquad S'-FP=(I-P)S'(I-P)\succeq0.
$$

因而 $S'-P=(S'-FP)-(1-F)P$ 是两个迹均为 $1-F$ 的正半定矩阵之差。任何二元测试给出的概率差绝对值至多为 $1-F$。[BellTwirl](../LeanPlayground/E17/BellTwirl.lean)、[BellTwirlRun](../LeanPlayground/E17/BellTwirlRun.lean) 和 [BellExact](../LeanPlayground/E17/BellExact.lean) 分别处理有限平均、协议树和误差等式。

由此，给定 $d,n,k,\delta$ 时，存在操作误差至多 $\delta$ 的完整协议，当且仅当存在得分至少 $2^k(1-\delta)$ 的协议。这一等价性由 `E17.prepares_iff_block` 证明。它允许为输出追加平均化步骤，原输出本身的迹距离可以更大。
