# 两份三维输入的零误差分离

[问题和速率定义](E17.md) · [行稀疏可分操作](E17-sparse.md) · [分离定理](../LeanPlayground/E17/GridSeparation.lean)

从两份三维反对称态 $R=\alpha_3^{\otimes 2}$ 出发，要求完整输出恰为一对 Bell 态。双方行稀疏的完备乘积 Kraus 族可以做到，因为 [`sparse_one_iff`](../LeanPlayground/E17/SparseExact.lean) 的条件为 $(3/2)^2\ge 2$。对有限轮双向 LOCC，Lean 证明了如下必要条件。

**若协议精确输出一对 Bell 态，至少有一条终端记录使双方的累积局域矩阵各有三个或更多非零列。** 这里的列采用原输入的计算基。沿一条记录将各方历次局域算子依次相乘，得到两个 $2\times9$ 矩阵。中间步骤允许任意完备局域测量，限制只在终端检查，且包括在 $R$ 上概率为零的记录。

以下定理位于 `E17.Grid`。三个条件逐级放宽，受限制的一方和非零位置都可随记录改变。

| 树 | 每条记录须满足的条件 | 零误差结论 |
| --- | --- | --- |
| `SparseRun` | 双方矩阵每行至多一个非零元 | `separation` 给出 `sparseBlock 3 2 1 0 ∧ ¬ localBlock 0` |
| `ThinRun` | 至少一方矩阵每行至多一个非零元 | `no_thin` 排除精确输出 |
| `TwoRun` | 至少一方矩阵总共至多两列非零，两列内的振幅任意 | `no_two` 排除精确输出 |

[GridFlatten](../LeanPlayground/E17/GridFlatten.lean) 的 `SparseRun.productTP` 把第一类树的终端记录汇成完备乘积族，保持输出不变。上表第一行说明反向构造会遇到障碍。下面证明最宽一类树的不可能性。

## 1. 将局域测量化为单边相加

把九列排在 $G=\{0,1,2\}^2$ 上。设节点处的累积矩阵为 $U,V$，记 $p_x=\|U_{\cdot x}\|^2$，$q_y=\|V_{\cdot y}\|^2$。Alice 测量时，完备性给出

$$
\sum_s\|(A_sU)_{\cdot x}\|^2
=\left(U^\dagger\Big(\sum_s A_s^\dagger A_s\Big)U\right)_{xx}=p_x.
$$

此时 $q$ 不变。Bob 测量时同理。[GridBase](../LeanPlayground/E17/GridBase.lean) 的 `Plan p q` 允许固定一方，逐项相加另一方的两个非负权重表。有限求和由二元相加实现。起点有两类。

- `Null` 要求每对有权重的 $x,y$ 至少一个坐标相同。
- `Pair` 要求双方支撑分别为 $\{x,x'\}$ 与 $\{y,y'\}$，各含两点。$x,y$ 在两个坐标上都不同。将 $(x,y)$ 在一个或两个坐标上交换双方符号，得到 $(x',y')$，且 $p_xq_y=p_{x'}q_{y'}$。

对未归一化输出 $S$，损失 $2\operatorname{Tr}[(I-\Phi_2)S]$ 非负且对分支求和可加。精确输出使每个叶子的损失都为零。[GridRun](../LeanPlayground/E17/GridRun.lean) 的 `Tree.initial_plan` 因此只需证明每个零损失叶子的权重满足 `Plan`，便能推出根节点满足 `Plan`，此时 $p=q=\mathbf1$。

## 2. 为什么单方两列就能配对

令叶子的累积矩阵为 $A,B$，$K=A\otimes B$。零损失和 $R\succeq0$ 给出 $(I-\Phi_2)KR=0$，因为 $(I-\Phi_2)KR^{1/2}$ 的平方范数为零。故 $KR$ 的每列按输出指标排成 $2\times2$ 矩阵后都是标量矩阵。若双方都行稀疏，[GridLeaf](../LeanPlayground/E17/GridLeaf.lean) 的 `leaf_classify` 可直接得到 `Null` 或 `Pair`。

一般情形用交换对称性，设 Alice 满足 `TwoColumns`，即非零列限于两个不同位置 $x,x'$。取 $p_xq_y>0$ 且两坐标均不同的一对 $(x,y)$。若没有这样一对，直接得到 `Null`。由 $\alpha_3=(I-F)/6$，$R$ 的这一列只有四个非零元，分别对应在各坐标交换或保留符号，模长均为 $1/36$。给定 Alice 的符号后，Bob 的符号唯一。故 $KR$ 的这一列乘以 $36$ 再排成矩阵，至多剩两项

$$
M+N=tI_2,\qquad
M=A_{\cdot x} B_{\cdot y}^{\mathsf T},\qquad
N=\pm A_{\cdot x'} B_{\cdot y'}^{\mathsf T}.
$$

若没有对应的 $y'$，取 $N=0$。两项的秩都至多一。若 $t=0$，显然两项等范数。若 $t\ne0$，由 $0=\det(tI_2-M)=t^2-t\operatorname{Tr}M$ 得 $N=\operatorname{adj}M$，仍有 $\|M\|_F=\|N\|_F$。所以 $y'$ 必存在，且 $p_xq_y=p_{x'}q_{y'}>0$。这个论证也覆盖相消导致输出为零的叶子。

[GridPartner](../LeanPlayground/E17/GridPartner.lean) 的 `partner_of_two` 由此得到 `Null` 或 [`Matched`](../LeanPlayground/E17/GridLink.lean)。固定 $x\ne x'$ 后，在二者不同的坐标上必须交换，在相同的坐标上必须保留，故 Bob 的配对互不重叠。[GridMatchPlan](../LeanPlayground/E17/GridMatchPlan.lean) 的 `Matched.plan` 每次分出一对作为 `Pair`，对剩余支撑大小归纳，最后归入 `Null`。[GridThin](../LeanPlayground/E17/GridThin.lean) 的 `two_plan` 将此结果用于整棵树。

## 3. 用有限表限制支撑

[GridMask](../LeanPlayground/E17/GridMask.lean) 用第 $3i+j$ 位记录 $(i,j)$ 处权重是否非零。非负权重相加对应支撑取并。[生成脚本](../scripts/e17/grid.py) 从叶子出发对单边取并和双方交换反复闭合，得到 4126 对候选支撑。[GridTable](../LeanPlayground/E17/GridTable.lean) 与 [GridSupport](../LeanPlayground/E17/GridSupport.lean) 用 Lean 内核检查闭合性和叶子覆盖，推出 `Plan.support`。证明只用此表给出的必要条件。表中也有双方全满的 $(511,511)$，因此还要考察权重。

[GridCases](../LeanPlayground/E17/GridCases.lean) 和 [GridSix](../LeanPlayground/E17/GridSix.lean) 核验了后续用到的有限情形。

- 一侧全满时，另一侧只能是空集、六点、八点或全满。六点恰好缺少某个排列 $e$ 的三个位置 $(i,e(i))$。若一侧恰缺一点，而另一侧包含该点，则另一侧必全满。
- 把缺失排列重标为主对角线后，六点的编码为 $238$。表中与它配对的支撑恰为三个方块 $\{i,j\}^2$ 的任意并，其中 $i<j$。特别地，若 $q_{kk}=0$，则 $q$ 的第 $k$ 行和第 $k$ 列全零。若 $q_{kk}>0$，则另外两个对角元至少一个为正。
- 若 $p$ 正好支撑在六个非对角位置，$q$ 的三个对角元均为正，则分拆 $p$ 时至少有一个子节点保留这六点，见 `Six.shrink`。

[GridSeven](../LeanPlayground/E17/GridSeven.lean) 还给出了对方每行都有非零权重时的限制。六点支撑若缺少一个排列，对方只能有七点或九点。七点支撑若缺少矩形的一对对角顶点，对方必缺少另外两个顶点，且至多再缺一点。见 `Plan.six_cases` 和 `Plan.seven_corners`。

## 4. 缺失排列由对方权重唯一确定

[GridCongruence](../LeanPlayground/E17/GridCongruence.lean) 的 `congr_iff` 允许双方共同重排行列并对各行各列作相同的正数缩放。配对的两个方向每个坐标都使用相同的两个符号，因此会乘上同一因子。这里仅用重排，设 $p$ 正好支撑在六个非对角位置。对 $i\ne j$ 和 $a\ne b$，[GridBalance](../LeanPlayground/E17/GridBalance.lean) 的 `Plan.balance` 给出

$$
p_{ia}q_{jb}\le p_{jb}q_{ia}+p_{ib}q_{ja}+p_{ja}q_{ib}.
$$

在叶子上，若左边非零，右边必有一项与其相等。不等式对任一方的相加保持。于是四项中若有两项为零，其余两项必相等。特别地

$$
p_{ij}q_{ji}=p_{ji}q_{ij}. \tag{1}
$$

**二阶主子式。** 对互异的 $i,j,k$，[GridStrict](../LeanPlayground/E17/GridStrict.lean) 的 `Plan.margin` 证明

$$
q_{ij}q_{ji}\le q_{ii}q_{jj},
\qquad q_{ii}q_{jj}q_{kk}>0\ \Longrightarrow\ q_{ij}q_{ji}<q_{ii}q_{jj}. \tag{2}
$$

若 $q_{ii}$ 或 $q_{jj}$ 为零，两边都为零。若 $q_{kk}=0$，由平衡式得 $p_{ik}q_{jj}=p_{jk}q_{ij}$ 和 $p_{ik}q_{ji}=p_{jk}q_{ii}$，消元后取等。三个对角元均正时，这个节点不可能是叶子。分拆 $p$ 时用 `Six.shrink` 对保留六点的子节点归纳。分拆 $q=u+v$ 时，由式 (1) 得 $u_{ij}v_{ji}=v_{ij}u_{ji}$，由子节点的式 (2) 得

$$
2u_{ij}v_{ji}\le 2\sqrt{u_{ii}v_{jj}v_{ii}u_{jj}}\le u_{ii}v_{jj}+v_{ii}u_{jj}.
$$

若父节点取等，必有 $u_{ii}v_{jj}=v_{ii}u_{jj}$。选取第 $k$ 个对角元为正的子节点，它在 $i,j$ 中至少有一个正对角元。上式与父节点的两个正对角元迫使该子节点的两个对角元都为正，与归纳得到的严格不等式矛盾。见 [`Margin.add`](../LeanPlayground/E17/GridMinor.lean)。

**三循环。** 当 $q$ 全满时，[GridCycle](../LeanPlayground/E17/GridCycle.lean) 的 `Plan.cycle` 还给出

$$
q_{01}q_{12}q_{20}=q_{10}q_{21}q_{02}. \tag{3}
$$

同样对树归纳。分拆 $p$ 时仍用 `Six.shrink`。分拆 $q$ 时选取非空的子支撑，记其权重为 $u$。若它全满，归纳得到 $u$ 的循环等式，再由式 (1) 转给 $p$。否则由 `Six.small` 可选互异的 $i,j,k$ 使 $u_{ij},u_{ji},u_{jj}>0$ 且 $u_{jk}=u_{kj}=0$。由平衡式得

$$
p_{ik}u_{jj}=p_{jk}u_{ij},\qquad
p_{ki}u_{jj}=p_{kj}u_{ji}.
$$

与式 (1) 联立即得 $p_{ij}p_{jk}p_{ki}=p_{ji}p_{kj}p_{ik}$。两种情形都可再由式 (1) 将 $p$ 的循环等式转给父节点的 $q$。

对全满的 $q$，式 (2) 说明每个对换的乘积都严格小于主对角乘积。三个严格不等式相乘，再用式 (3)，可知两个三循环的乘积也各自严格小于主对角乘积。还原重标后，[GridMaximum](../LeanPlayground/E17/GridMaximum.lean) 的 `Plan.strict_max` 说明缺失排列 $e$ 是 $f\mapsto\prod_i q_{i,f(i)}$ 的唯一最大点。因此固定全满的 $q$ 后，所有可与之配对的六点支撑都相同。

## 5. 根节点矛盾与结论边界

[GridRoot](../LeanPlayground/E17/GridRoot.lean) 对树归纳，证明一侧全满时另一侧既不能全满也不能恰缺一点。叶子满足此性质。若相加时固定全满的一侧，根据支撑表和归纳假设，两个子节点的另一侧只能为空或六点。由 `unique_six`，两个非空支撑相同，取并后仍至多六点。反过来，若相加的一侧变为全满，以上论证已经排除了固定的一侧也全满。若固定的一侧恰缺一点，包含该点的子支撑已全满，又与归纳假设矛盾。

结合支撑表就得到 `Plan.six_of_full`，即全满一侧的非空伙伴必为缺少一个排列的六点支撑。因此根节点的两张全一权重表不满足 `Plan`，即 `impossible`。结合 `two_plan` 得到分离。证明没有给出与轮数无关的正误差下界，无法排除可达输出态的闭包包含 Bell 态。双方在某些记录上都有三列或更多非零列时，上述叶子配对论证也不再适用。一般双向 LOCC 的两份零误差问题和渐近速率 $D_3$ 均不能由此确定。

## 6. 放宽终端条件后仍能得到什么

**精确协议的首轮测量。** 将 $U$ 的列按两份输入排列，写 $U_a v=U(a\otimes v)$，也可以交换两份输入。[GridViable](../LeanPlayground/E17/GridViable.lean) 的 `first_full` 证明，在精确协议的第一步，Alice 每个非零结果 $U$ 都满足 $a\ne0\Rightarrow U_a\ne0$。这条必要条件对后续测量和终端算子均无稀疏要求。

证明利用 [GridSlice](../LeanPlayground/E17/GridSlice.lean) 的 `slice_leaf`。在有精确后续协议的节点上，若 $V_a=0$，将第一份输入限制为 $a\wedge b$，就只剩下第二份输入上的一对映射 $C=U_a,D=V_b$。两者均非零时，[WedgePath](../LeanPlayground/E17/WedgePath.lean) 和 [WedgeGram](../LeanPlayground/E17/WedgeGram.lean) 给出相同的非平凡核及成正比的 Gram 矩阵。叶子上，$Cu(Dv)^{\mathsf T}-Cv(Du)^{\mathsf T}$ 为标量矩阵。第 2 节的等范数结论给出 $\|Cu\|^2\|Dv\|^2=\|Cv\|^2\|Du\|^2$，此式对任一方的完备测量求和保持。共同核的非平凡性从二维输出沿树向上传递。第一步若有 $U_a=0$，交换双方后，另一方的恒等映射在 $a\ne0$ 处的切片是单射，迫使所有 $U_b=0$，与 $U\ne0$ 矛盾。

更一般地，若 $V_a=0$ 而 $C=U_a\ne0$，每个 $V_b^\dagger V_b$ 都是 $C^\dagger C$ 的非负倍数。选定 $Cv\ne0$，倍数就是 $\|V_bv\|^2/\|Cv\|^2$。对 $b$ 极化，[GridSliceGram](../LeanPlayground/E17/GridSliceGram.lean) 的 `missing_product` 得到 $V^\dagger V=L\otimes(C^\dagger C)$，其中 $L\succeq0$。若 $V\ne0$，`missing_other` 还给出另一份输入上被 $V$ 整体湮灭的非零方向。

**一方支撑为方形。** [GridSquare](../LeanPlayground/E17/GridSquare.lean) 的 `plan_iff_of_square` 证明，对非负权重，若 $q$ 正好占据一个 $2\times2$ 方形，则第 4 节的全部平衡不等式已足以推出 `Plan p q`。重标方形后，外侧孤立角的 $p$ 权重被迫为零，两条外侧边带各自满足配对等式。方形内四个方向的质量均不超过总质量的一半，因而可以拆为等重对。具体地，将四段质量按顺序排成圆周，每一点与对径点配对。每段长度至多半周，故同段内部配对的长度为零。Lean 用六个非负数显式给出各对的质量。

如何得到这里所需的平衡式？[GridRectangle](../LeanPlayground/E17/GridRectangle.lean) 的 `rectangle_supported` 在输入支撑内给出每个矩形的四项交错和。设在某一节点，四项经过局域算子后写为 $\sum_t u_t v_t^{\mathsf T}$，符号并入 $u_t$。若两族向量分别两两正交，[纯态判据](../LeanPlayground/E17/PureCriterion.lean) 与 [`E17.orthogonal_bound`](../LeanPlayground/E17/OrthogonalTerms.lean) 给出

$$
2\|u_i\|^2\|v_i\|^2\le\sum_t\|u_t\|^2\|v_t\|^2.
$$

右边由正交性等于矩阵的 Frobenius 范数平方，左边来自在纯态判据中测试 $\overline{v_i}$。若 $v_i=0$，不等式直接成立。每个矩形都具备这种正交性时，就得到所需的全部平衡式。一般节点是否可归入这些情形，仍需额外的几何论证。

## 7. 不同节点使用不同局域基时，怎样合并计划

[GridDiagonal](../LeanPlayground/E17/GridDiagonal.lean) 的 `diagonal_balance`、`diagonal_square` 完成了上节的推导。实际协议中，每个节点的两个列族可能需要先换基才能分别正交。用 $U,V$ 表示两份输入各自的换基矩阵。双方都在输入端复合 $U\otimes V$，节点局域效应 $X$ 变为

$$
X'=(U\otimes V)^\dagger X(U\otimes V).
$$

[CommonFilter](../LeanPlayground/E17/CommonFilter.lean) 的 `Run.common` 证明这种变换保持精确后续协议的零损失条件，允许任意份数，甚至允许奇异矩阵。理由是每份的反对称投影都与双方相同的线性变换对易。新的输入支撑仍在旧支撑内，可在其上重用原协议。这里处理的是未归一化分支，不要求换基本身为保迹操作。[GridFrame](../LeanPlayground/E17/GridFrame.lean) 的 `frame_square` 据此在新基中直接推出计划。

称支撑为六位、七位或九位的权重表为规则表，六、七位的形状见第 3 节。若节点有计划、固定侧为规则表且另一侧非空，固定侧的任意两行不成比例，任意两列也不成比例。前两种情形由缺失位置直接得出，九位情形用严格子式。于是固定侧决定了两组基的轴，允许重排和非零缩放。

[GridAxes](../LeanPlayground/E17/GridAxes.lean) 的 `Axes.unique` 给出代数证明。若对角权重 $p$ 经可逆换基 $U\otimes V$ 后仍然对角，对 $k\ne k'$，其对应的非对角块满足

$$
V^\dagger\operatorname{diag}_j\!\left(\sum_i\overline{U_{ik}}U_{ik'}p_{ij}\right)V=0.
$$

消去 $V$ 可知对每个 $j$ 都有 $U^\dagger\operatorname{diag}_i(p_{ij})U=D_j$ 为对角矩阵。若 $U$ 同一列的两个分量均非零，等式 $p_{ij}U_{ik}=((U^\dagger)^{-1})_{ik}(D_j)_{kk}$ 将使对应两行的所有二阶子式均为零，矛盾。因此 $U$ 为置换和非零缩放的复合。交换两坐标也得到 $V$ 的结论。`Plan.transport_regular` 将另一侧的权重和计划同时搬运到新基。

[GridFusion](../LeanPlayground/E17/GridFusion.lean) 证明了不同基中给出的计划可以在固定侧上对齐，并在另一侧相加。若合并后的另一侧在任何乘积基下都没有整行或整列消失，即满足 `FullSymbols`，支撑分类使它也成为规则表，可以交换双方继续归纳。

[GridAssembly](../LeanPlayground/E17/GridAssembly.lean) 的 `no_assembly` 排除了以下方法得到两个单位效应。

1. 从有精确后续协议的节点出发，要求在某个共同乘积基下效应都对角，一侧为规则表，另一侧支撑恰好是方形。每个起点可选不同的基。
2. 固定规则侧，将另一侧的效应相加。满足上述全符号条件时可交换双方。
3. 反复有限次。若能得到两个单位效应，任意可逆换基仍会给出两个满秩效应，导致计划的两侧都占满九个位置，违反 `Plan.six_of_full`。

这个结论覆盖了[候选几何证明](E17-geometry.md)中规则表的合并过程。归纳起点要求特定的同时对角化。证明还需确定一般精确协议产生哪些类型的节点，并检查各类型之间的过渡。
