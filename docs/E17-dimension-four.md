# 四维反对称态的区间与有限块上界

[结论表](../README.md) · [渐近上界](../LeanPlayground/E17/FourDimensional.lean) · [有限块上界](../LeanPlayground/E17/FourFinite.lean) · [独立整数核对](../scripts/e17/verify_dim4.py)

## 1. 结论

对局域维数 $4$，Lean 证明
$$
0.3546815935 < D_4 \le \frac14\log_2\!\left(\frac{10079402}{2109375}\right)
< \frac14\log_2(24/5)<\log_2(3/2).
$$
第一条不等式使用[相干压缩](E17-compression.md)，先代入三维证书，再以 $k=3$、$r=0.0003930763034845225$ 转移到四维。新上界约为 $0.564130636420$，此前的四步比较给出约 $0.565758601458$，最后一项是四维的对数负性上界。[FourDimensional](../LeanPlayground/E17/FourDimensional.lean) 分别验证了新上界和它对两个旧上界的严格改进。

新上界来自第三矩。对任何 $n$ 份输入和 $k$ 对 Bell 目标，有限完备可分操作的归一化 Bell 测试概率满足
$$
F\le\left(\frac{10079402}{2109375}\right)^{n/4}2^{-k}.
$$
有限轮双向 LOCC 是其中的特例。若每份输入的目标 Bell 对数 $k/n$ 比 $\log_2(10079402/2109375)/4$ 高出固定的 $\delta>0$，则 $F\le2^{-\delta n}$。

## 2. 区分四维局域寄存器与六维支撑

令 $E_{ij}=|i\rangle\langle j|-|j\rangle\langle i|$，$i<j$。把六条边按 $01,02,03,12,13,23$ 排列，记相应矩阵为 $E_0,\ldots,E_5$。单份态是秩六投影除以六。对 $n$ 份态支撑内的任意向量，把两方指标分别作为矩阵的行和列，得到

$$
M=C(v)=\sum_x v_x E_{x_1}\otimes\cdots\otimes E_{x_n},
\qquad \|M\|_F^2=2^n\|v\|^2.
$$

[DimFourSupport](../LeanPlayground/E17/DimFourSupport.lean) 按第一对局域指标划分子矩阵，利用反对称性恢复六个独立分块，再对剩余坐标归纳。$v$ 允许在所有坐标间相关。

对 $x,y\in\{0,\ldots,5\}^3$，定义 $216\times216$ 矩阵

$$
K_{xy}=\operatorname{Tr}
(E_{x_0}^{\dagger} E_{y_2} E_{x_1}^{\dagger} E_{y_1} E_{x_2}^{\dagger} E_{y_0}).
$$

[DimFourTrace](../LeanPlayground/E17/DimFourTrace.lean) 把 $\operatorname{Tr}((MM^\dagger)^3)$ 写为对 $v^{\otimes3}$ 测试 $K^{\otimes n}$ 的期望。张量因子先按同一坐标的三个副本分组。[DimFourKernel](../LeanPlayground/E17/DimFourKernel.lean) 利用每条边只有两个非零矩阵元的性质，把局域迹化为两条可能的路径，验证整数函数与复矩阵表达式相等。

## 3. 五步比较

令 $G_0=200000000K$、$G_5=403176080I$。中间四个整数矩阵由 [dim4.json](../scripts/e17/dim4.json) 的系数构造，Lean 中的整数见 [DimFourMiddle](../LeanPlayground/E17/DimFourMiddle.lean)。每一步对指定副本做部分转置 $\Gamma_S$，同时核验两个符号
$$
\Gamma_{S_i}(G_{i+1}-G_i)\succeq0,\qquad
\Gamma_{S_i}(G_{i+1}+G_i)\succeq0.
$$

| 步 $i$ | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| $S_i$ | $\{2\}$ | $\varnothing$ | $\{0\}$ | $\{1\}$ | $\{2\}$ |

与[三维比较](E17-converse.md)一样，同时控制两个符号就能把比较推广到任意张量幂。部分转置可以移到对应副本上的复共轭测试向量。把比较链各项除以共同的整数尺度，终点为 $\beta I$，其中
$$
\beta=\frac{403176080}{200000000}=\frac{5039701}{2500000}.
$$

由 [DimFourPower](../LeanPlayground/E17/DimFourPower.lean) 和 [DimFourComparison](../LeanPlayground/E17/DimFourComparison.lean)，最终得到

$$
\operatorname{Tr}((MM^\dagger)^3)
\le \beta^n\|v\|^6
=\left(\frac{\beta}{8}\right)^n\|M\|_F^6
=\left(\frac{5039701}{20000000}\right)^n\|M\|_F^6.
$$

**分块核验。** 每条边为两个端点各贡献一次计数。非零的迹项形成闭合路径，奇数位和偶数位的端点计数相同。对被转置的副本改取负号后，这条守恒关系继续成立。每个符号矩阵因而分解成 44 块，大小分别为 $15,6,3,1$，数量分别为 $6,8,24,6$。[DimFourGuard](../LeanPlayground/E17/DimFourGuard.lean) 与 [DimFourBlock](../LeanPlayground/E17/DimFourBlock.lean) 证明块外为零，[Rows](../LeanPlayground/E17/DimFour/Rows.lean) 检查每个指标都被自己的块覆盖。块内等式用整数 Gram 分解与 `decide +kernel` 逐项核验。

## 4. 从支撑纯态到混合态协议

[Projector](../LeanPlayground/E17/Projector.lean) 与 [MomentRate](../LeanPlayground/E17/MomentRate.lean) 保留两个不同的维数。局域维数为 $4^n$，归一化投影的秩为 $6^n$。秩因子使第三矩常数变为
$$
c=\frac{8}{\beta}\left(\frac64\right)^3
=\frac{27}{\beta}=\frac{67500000}{5039701}.
$$
对每个叶子的局域算子使用[六次幂截断估计](../LeanPlayground/E17/SixthCut.lean)，再对输入态和单位矩阵分别利用保持迹条件。若 $a^4 c=4^3$，取截断参数 $16a^n$，可得未归一化分数 $s=2^kF\le4a^n$。由 [DimFourRate](../LeanPlayground/E17/DimFourRate.lean) 中的常数关系，
$$
a^4=\frac{4^3}{c}=\frac{64\beta}{27}=\frac{10079402}{2109375}.
$$
把同一完整可分操作独立重复 $t$ 次，则 $s^t\le4a^{nt}$，故 $s\le a^n$。这一步用的是完整操作的张量封闭性，见 [ProductTensor](../LeanPlayground/E17/ProductTensor.lean)。

## 5. 复核与重新生成

下列第一条命令从定义计算局域迹，使用整数消元独立检查五步中两个符号对应的全部十个 $216\times216$ 矩阵。后两条命令会重新生成仓库中的中间矩阵和 Gram 证书。

```bash
python3 -I -S -B scripts/e17/verify_dim4.py
python3 -I -S -B scripts/e17/four_data.py
python3 -I -S -B scripts/e17/four.py
```

Lean 的证明只依赖已提交的 Lean 文件。生成器和具体的数值搜索方法不在证明的信任范围内。
