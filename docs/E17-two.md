# 两份三维反对称态制备一对 Bell 态

[结论表](../README.md) · [协议定义](../LeanPlayground/E17/TwoBasic.lean) · [最终定理](../LeanPlayground/E17/TwoQutrit.lean) · [检查文件](../checks/E17.lean)

输入是 $\alpha_3^{\otimes2}$，目标是 $\Phi_2$，误差按所有二元测试定义。这一有限长度问题能直接比较不同操作条件。

| 操作 | 迹距离 | Lean 定理 |
| --- | --- | --- |
| Alice 首轮每个结果的非零列置于一个 $2\times2$ 乘积集合内，后续自由交互 | 最小值 $1/8$ | [Box.binary_error](../LeanPlayground/E17/BellCriterion.lean) |
| 一般有限轮双向 LOCC | 可达误差 $\le (3-2\sqrt2)/8\approx0.02144661$ | [two_qutrit](../LeanPlayground/E17/TwoQutrit.lean) |
| 完备的可分操作，双方每行至多一个非零元 | 最小值 $0$ | [sparse_exact_output](../LeanPlayground/E17/SparseZeroRate.lean) |

第二行给出具体协议，其最小误差尚未确定。第三行使用联合选择的乘积 Kraus 算子族。[局域树的限制](E17-grid.md) 表明，即使每条终端记录只要求某一方的算子至多有两个非零列，仍无法在有限轮内精确制备目标。允许双方在同一条记录上都使用更多列时，[一般情形的候选证明](E17-geometry.md) 还有待验证。对于 $d\ge4$，则已有[不限制终端算子的严格误差下界](E17-double.md)。

## 1. Alice 同时保留六个字串

在局域计算基中写 $uv$ 表示第一份输入的标签为 $u$、第二份为 $v$。Alice 取对角滤波器

$$
A|uv\rangle=\mathbf 1_{u\ne v}|uv\rangle .
$$

它的非零列遍及六个字串，超出单个二元乘积集合的容量。$A$ 本身只是一个测量结果。为实现完整协议，令 $U_s$ 遍历两坐标独立的循环移位和符号变化，共 $N$ 个选择。Alice 使用 $\sqrt{9/(6N)}\,A U_s$，公开 $s$。Bob 先作用同一个 $U_s$。每份输入在双方共同作用下不变，且

$$
\sum_s U_s^\dagger A^\dagger A U_s=\frac{6N}{9}I.
$$

因此局域测量完备。只需算出固定 $A$ 的未归一化分数，乘以 $9/6$ 就是完整协议的总分。这里没有丢弃概率为 $1/3$ 的失败事件。见 [BoxCompletion](../LeanPlayground/E17/BoxCompletion.lean) 的 `complete_filter`。

## 2. Bob 依照两个标签是否相同调整振幅

Bob 回复 $j\in\{0,1,2\}$。他的对角测量算子 $B_j$ 略去包含 $j$ 的字串。在剩余字串中，两个标签不同时保留振幅一，两个标签相同时保留振幅 $1/\sqrt2$。重复字串恰好在两个回复中保留，非重复字串仅在一个回复中保留。因此 $\sum_j B_j^\dagger B_j=I$。

Alice 随后在六个字串中区分三组，每组两个字串。以 $j=2$ 为例，下表每格按输出行 $0,1$ 的顺序给出两个输入字串。Alice 把相应的相位乘到输出行上。Bob 听到 $i$ 后再区分 $l=0,1$。

| $i$ | Alice 的字串 | Alice 的相位 | Bob 的字串，$l=0$ | Bob 的字串，$l=1$ |
| --- | --- | --- | --- | --- |
| 0 | $01,10$ | $+,+$ | $10,01$ | $11,00$ |
| 1 | $02,12$ | $+,-$ | $10,00$ | $11,01$ |
| 2 | $20,21$ | $+,-$ | $01,00$ | $11,10$ |

其余 $j$ 由符号循环平移得到。[TwoInstrument](../LeanPlayground/E17/TwoInstrument.lean) 核验完备性、相位和选取字串的单射性。[TwoPick](../LeanPlayground/E17/TwoPick.lean) 用单列算子补齐表外的输入列，并给补充分支记零分。

## 3. 每个回复贡献多少分

目标得分是 Bell 测试通过概率的两倍。令 $b_t$ 是给定 $(j,i,l)$ 时 Bob 在输出行 $t$ 选择的字串对应的滤波振幅。每份三维输入的非零矩阵元为 $\pm1/6$。[TwoEntry](../LeanPlayground/E17/TwoEntry.lean) 核验 Alice 的相位消去所有相关的反对称符号。除 $i=0,l=1$ 的零贡献分支外，Bell 测试所用的四个矩阵元等于 $b_t b_u/36$，其中 $t,u\in\{0,1\}$。

对固定的 $j$，$i=0$ 贡献 $4/36$，其余四个分支各贡献 $(1+1/\sqrt2)^2/36$。[TwoSum](../LeanPlayground/E17/TwoSum.lean) 与 [TwoQutrit](../LeanPlayground/E17/TwoQutrit.lean) 合计得到

$$
s=\frac96\cdot3\cdot\frac{4+4(1+1/\sqrt2)^2}{36}
=\frac54+\frac1{\sqrt2}.
$$

最后使用[有限 Bell 平均化](E17-single.md)，可得到完整输出，迹距离至多 $1-s/2=(3-2\sqrt2)/8$。固定两份输入的误差界不能直接当成渐近可达速率。重复使用一个固定误差的输出，还需要控制总误差。
