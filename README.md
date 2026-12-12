# Lean Playground

## A36 · 环上的连续时间量子行走

**在所有 $n\ge3$ 的环图中，恰好 $C_3$ 和 $C_4$ 能在某个时刻精确均匀混合。** 本仓库用 Lean 4 证明了 [Open Quantum Problems A36](https://openquantumproblems.com/p/A36) 的这一分类。三角形可取 $t=2\pi/9$，正方形可取 $t=\pi/4$。这两个时刻分别对相应环的所有起点同时有效。

设 $A$ 是环图的邻接矩阵，$U(t)=\exp(itA)$。对所有更大的环，结论还可逐列陈述

$$
\forall n\ge5,\quad \forall t\in\mathbb R,\quad
\forall j\in V(C_n),\quad \exists i\in V(C_n),\qquad
|U(t)_{ij}|^2\ne\frac1n.
$$

终点 $i$ 可以随时间和起点而变。该结论允许任意素因子分解和任意实数时刻，覆盖题面单列的 $C_{21}$、$C_{3p}$ 和 $C_{p^k}$ 子目标（均取 $n\ge5$）。它不提供偏差的一致正下界，也不判定近似均匀混合。

| 在 [Results.lean](LeanPlayground/A36/Results.lean) 中查找 | 陈述 |
| --- | --- |
| [`A36.cycleGraph_noMixing_all`](LeanPlayground/A36/Results.lean#L560) | $n\ge5$，任意时刻、任意起点，至少有一个终点的概率偏离 $1/n$ |
| [`A36.cycleGraph_mixing_iff`](LeanPlayground/A36/Results.lean#L568) | $n\ge3$，存在使全部转移概率相等的实数时刻，当且仅当 $n=3$ 或 $4$ |
| [`A36.cycleGraph_mixing_iff_pos`](LeanPlayground/A36/Results.lean#L582) | 要求时刻严格为正，分类相同 |
| `A36.mixing_three`、`A36.mixing_four` | 两个正例的显式时刻 |

这三条标准图定理直接使用 mathlib 的 `SimpleGraph.cycleGraph`、`adjMatrix` 和 `NormedSpace.exp`。例如逐列版本的类型为

```lean
theorem cycleGraph_noMixing_all {n : ℕ} (hn : 5 ≤ n) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ)
```

## 反证如何覆盖所有环长

从 [`noMixing_all` 的证明](LeanPlayground/A36/Results.lean#L546-L557) 可以看到整个反证。假设某个 $n\ge5$ 的环在某一实数时刻从某个顶点出发精确均匀混合。记 $k$ 为 $n$ 的不同素因子个数，$r$ 为全部傅里叶相位生成的域在 $\mathbb Q$ 上的超越次数。

1. **先排除偶数和素数幂。** [傅里叶与剩余域](docs/A36.md) 从矩阵指数导出相位自相关等式。赋值极值支撑与稀疏多项式的重数界处理素数幂。半圈对称及六点环的单独消元处理偶数。
2. **奇合数环必须有足够多的独立相位。** [相位域的超越次数](docs/HalfRank.md) 给出 $\varphi(n)\le4r$。在[两个极端的赋值层](docs/Flags.md)中，空间支撑与傅里叶支撑的限制把这个下界变成维数约束。用切片计数和行分解可推出 $k\ge6$。
3. **用二阶矩排除 6 至 12 种素因子。** [偶函数的二次迹界](docs/Moment.md) 对上述两个支撑分别计数。[反射项估计](docs/Mirror.md) 利用单位群平均、局部特征和及中国剩余定理控制误差。$6\le k\le12$ 时，42 组整数证书覆盖所有指数和所有素数大小，两个支撑能容纳的总维数严格小于 $\varphi(n)/4$。
4. **当 $k\ge13$，比较同一个高度向量的层数上界和下界。** [对数高度与二次变分](docs/Levi.md) 在相位的代数关系所定义的集合上构造一个高度向量和 $r$ 个正交单位向量，后者在每个等高层上恒定。[三次矩与投影](docs/Cubic.md) 一方面要求高度层足够多，另一方面迫使各高度与中位数的平均绝对偏差至少为 $0.76158$。把二次迹界用于中位数两侧，得到的总层数上界严格小于所需的下界。

第 3 步和第 4 步都使用 [`Mirror.bound`](LeanPlayground/A36/Mirror/Bound.lean)。[最后的组合](LeanPlayground/A36/Levi/Exclude.lean) 将第 4 步的高度和正交向量送入 [`Cubic.contradiction`](LeanPlayground/A36/Cubic/Contradiction.lean)。所有数值阈值都在 Lean 中用精确不等式核验。

### 其他可独立阅读的结果

- [21 点环](docs/A36.md#4-15-与-21-点环) 将 177,147 个候选标记筛到 12 个，再作精确消元。[25 点环](LeanPlayground/A36/Cycle25/Ideal.lean) 另有一个平坦相位向量无法由真实演化达到的证明。
- [混合因子环长](docs/MixedCycles.md) 给出若干小环的直接证明，并用两个例子说明只考察最高赋值层的局限。
- [代数时刻定理](LeanPlayground/A36/AlgebraicTime.lean) 证明，对任意 $n\ge3$ 及非零实代数数时刻，每一项转移概率均为超越数。

## 代码目录

| 路径 | 内容 |
| --- | --- |
| [Matrix](LeanPlayground/A36/Matrix.lean) · [Spectrum](LeanPlayground/A36/Spectrum.lean) · [Fourier](LeanPlayground/A36/Fourier.lean) | 矩阵指数、相位乘积、自相关判据 |
| [PrimePower](LeanPlayground/A36/PrimePower/) | 赋值环、极值支撑与稀疏多项式 |
| [Patterns](LeanPlayground/A36/Patterns/) · [Cycle21](LeanPlayground/A36/Cycle21/) | 筛选条件、位并行枚举及最后一个轨道的消元 |
| [Cycle25](LeanPlayground/A36/Cycle25/) · [OddGaps](LeanPlayground/A36/OddGaps.lean) | 理想平坦相位与谱间隙之比的无理性 |
| [Even](LeanPlayground/A36/Even.lean) · [Small](LeanPlayground/A36/Small.lean) | 偶数环的半圈对称、六点环消元和两个正例 |
| [Candidates](LeanPlayground/A36/Candidates.lean) · [Transcendence](LeanPlayground/A36/Transcendence.lean) | 将代数性结论用于真实演化，排除非零时刻 |
| [Balance](LeanPlayground/A36/Balance.lean) · [AllLevels](LeanPlayground/A36/AllLevels.lean) · [ZeroRatio](LeanPlayground/A36/ZeroRatio.lean) | 所有赋值阈值的计数与奇数环的零频比值 |
| [ThreePrime](LeanPlayground/A36/ThreePrime/) · [Ternary](LeanPlayground/A36/Ternary/) | 傅里叶分块、两端支撑互斥与三列块的矩条件 |
| [FiveThree](LeanPlayground/A36/FiveThree/) · [SevenThree](LeanPlayground/A36/SevenThree/) | 五倍与七倍三的幂 |
| [PrimeGrid](LeanPlayground/A36/PrimeGrid.lean) · [Cycle35](LeanPlayground/A36/Cycle35/) · [Cycle55](LeanPlayground/A36/Cycle55/) | 素数特征下的宽度、行列计数与支撑排除 |
| [FiveRows](LeanPlayground/A36/FiveRows/) · [Cycle65](LeanPlayground/A36/Cycle65/) | 五行的通用支撑界与 65 点环的二次特征卷积 |
| [Tangent](LeanPlayground/A36/Tangent/) · [HalfRank](LeanPlayground/A36/HalfRank/) | 代数独立相位个数的上界与下界 |
| [Flags](LeanPlayground/A36/Flags/) | 无穷远纤维、赋值层、傅里叶支撑的维数与多方向计数 |
| [Rows](LeanPlayground/A36/Rows/) | 素数阶的行分解、反射对和两种观察顺序的平均 |
| [Mirror](LeanPlayground/A36/Mirror/) · [Moment](LeanPlayground/A36/Moment/) | 局部特征和、反射迹、整数证书与中位数两尾计数 |
| [Levi](LeanPlayground/A36/Levi/) | 多项式向量场、对数高度闭锥、齐次极小化和等高约束 |
| [Ramanujan](LeanPlayground/A36/Ramanujan/) · [Cubic](LeanPlayground/A36/Cubic/) | 原始频率投影、傅里叶旗标、三次矩上下界及层数矛盾 |
| [LayerPairing](LeanPlayground/A36/LayerPairing.lean) | 各赋值层上的倒数配对 |
| [Uncertainty](LeanPlayground/A36/Uncertainty.lean) · [Separation](LeanPlayground/A36/Separation.lean) | 稀疏支撑、谱分离与互补支撑判据 |
| [AlgebraicTime](LeanPlayground/A36/AlgebraicTime.lean) | 所有环长在非零代数时刻的转移概率 |
| [vendor/diaz](vendor/diaz/) | 盖尔丰德–施奈德与林德曼–魏尔斯特拉斯定理的 Lean 证明、上游版本与许可证 |

## 构建与核验

项目使用本地检查，不自动运行 GitHub Actions。安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。Lean 和 mathlib 均固定在 v4.36.0。

```sh
lake exe cache get
lake build Diaz
lake build
lake env lean checks/Statements.lean
lake env lean checks/Axioms.lean
```

第一条命令用于加速首次构建。如果无法访问 mathlib 缓存，可跳过该命令并用 `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build` 从源码构建。仅重放主结果模块的内核检查可运行 `lake env leanchecker LeanPlayground.A36.Results`。只检查 21 点环筛选可运行 `lake build LeanPlayground.A36.Cycle21.Enumeration`。

[陈述检查](checks/Statements.lean) 直接使用 mathlib 的环图和矩阵指数核对完整分类、各环长族和代数时刻的结论。[公理检查](checks/Axioms.lean) 递归收集 261 项定理的依赖，出现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理即报错。有限枚举用 `decide +kernel`。两个超越数定理都提供了 Lean 源码。

可选的 `python3 checks/support_examples.py` 复现两组辅助向量，用来检验推广思路的局限。Lean 构建和公理检查都不依赖 Python。

## 背景材料

形式化从 A36 的两份中文分析稿出发，沿用了 21 点环的极值标记和 25 点环的理想相位计算。相关文献线索包括 [Godsil、Mullin 与 Roy](https://arxiv.org/abs/1301.5889)、[Cao 与 Zhu](https://arxiv.org/abs/2607.04207) 及 [Gray 等人](https://arxiv.org/abs/2607.28345)。[TrureTuring 的 21 点环条目](https://www.trureturing.org/knowledge/node/a623064605b1c3a10597081a1100e71ec5d0697680aca282f56561f7f405da0b/) 提供了另一条研究线索。本仓库中的 21 点环证书由 Lean 直接验证，无需下载其他项目的枚举数据。这里报告的是本仓库的形式化结果，不主张文献首创性。
