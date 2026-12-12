# Lean Playground

## A36 · 环上的连续时间量子行走

对环图 $C_n$ 的邻接矩阵 $A$，令 $U(t)=\exp(itA)$。从顶点 $j$ 出发，时刻 $t$ 在顶点 $i$ 的概率是 $|U(t)_{ij}|^2$。[A36](https://openquantumproblems.com/p/A36) 问哪些环长能使全部概率同时等于 $1/n$。

**Lean 已证明，$3\le n<255255$ 时，恰好 $C_3$ 和 $C_4$ 能精确均匀混合。** 对更大的环长，也已排除全部偶数和至多含五种不同素因子的数。证明覆盖题面单列的 $C_{21}$、$C_{3p}$（素数 $p\ge5$）和 $C_{p^k}$（$k\ge2$，$n\ge5$）三个子目标。

**A36 一般猜想尚未证完。** 最小未被下述全时刻定理覆盖的环长是 $255255=3\times5\times7\times11\times13\times17$。对任何环长 $n\ge3$，非零实代数数时刻的每个转移概率都是超越数。因而剩下的情形只涉及某些奇合数环长和超越数时刻。这里讨论精确相等，不判定能否任意逼近均匀分布，也不主张文献首创性。

| 环长或条件 | 结论 | Lean 定理 |
| --- | --- | --- |
| $3$、$4$ | 分别在 $2\pi/9$、$\pi/4$ 均匀 | `A36.mixing_three`、`A36.mixing_four` |
| $n\ge5$ 且为偶数或至多有五种不同素因子 | 任意实数时刻均不可能，包括 $21,25,77,105,1155,15015,85085$ | `A36.cycleGraph_noMixing_five_factors` |
| $3\le n<255255$ | 完整分类，所有起点共用一个时刻 | `A36.cycleGraph_mixing_iff_of_lt_255255` |
| $n\ge3$、$t\ne0$ 且 $t$ 代数 | 任意一项概率都超越 | [`A36.cycleGraph_transcendental_probability`](LeanPlayground/A36/AlgebraicTime.lean) |

## 如何阅读证明

从 [Results.lean](LeanPlayground/A36/Results.lean) 的 `A36.cycleGraph_mixing_iff_of_lt_255255` 和 `A36.cycleGraph_noMixing_five_factors` 开始。前者给出有限范围内的完整分类。后者对上表的环长族给出全时刻结论，直接使用 mathlib 的图、矩阵及指数函数。它通过 [CycleGraph.lean](LeanPlayground/A36/CycleGraph.lean) 把下面的定义转写为标准环图的表述。量词覆盖所有实数时刻和所有起点。

```lean
def NoMixing (n : ℕ) [NeZero n] : Prop :=
  ∀ (t : ℝ) (j : ZMod n), ∃ i : ZMod n, ‖transition n t i j‖ ^ 2 ≠ 1 / (n : ℝ)
```

[中文证明导读](docs/A36.md) 解释了从邻接矩阵到剩余域上零卷积的推导。关键思路是假设某个相位超越，选择让这个相位落在极大理想中的赋值环，把极大和极小赋值对应的项约化到剩余域。素数幂情形使用多项式在 1 处的重数界，21 点环则把 177,147 个标记筛到 12 个，再精确消元。最后只需两个相位的代数性即可应用盖尔丰德–施奈德定理。

[混合因子环长的证明](docs/MixedCycles.md) 说明如何先在特征零下比较傅里叶支撑大小，再在正特征下排除所有可能的分布。`A36.remaining_of_mixing` 汇总了任何潜在反例都必须满足的必要条件。

[相位域的超越次数](docs/HalfRank.md) 证明，若 $n\ge5$ 在某个时刻均匀混合，相位域的超越次数 $r$ 必满足 $\varphi(n)\le 4r<n$。其中下界来自所有非零时刻的指数和估计，上界来自傅里叶方程的域导子。见 `A36.rank_interval_of_mixing`。

[从独立相位到多素因子环长的全时刻排除](docs/Flags.md) 解释如何让多个独立相位同时达到赋值极值，再用切片计数、互补方向的二阶矩和奇素数的行分解排除更多环长。见 `A36.six_primes_of_mixing`。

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
| [LayerPairing](LeanPlayground/A36/LayerPairing.lean) | 各赋值层上的倒数配对 |
| [Uncertainty](LeanPlayground/A36/Uncertainty.lean) · [Separation](LeanPlayground/A36/Separation.lean) | 稀疏支撑、谱分离与互补支撑判据 |
| [AlgebraicTime](LeanPlayground/A36/AlgebraicTime.lean) | 所有环长在非零代数时刻的转移概率 |
| [vendor/diaz](vendor/diaz/) | 盖尔丰德–施奈德与林德曼–魏尔斯特拉斯定理的 Lean 证明、上游版本与许可证 |

## 构建与核验

项目使用本地检查，不自动运行 GitHub Actions。安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。Lean 和 mathlib 均固定在 v4.36.0。

```sh
lake exe cache get
lake build
lake env lean checks/Statements.lean
lake env lean checks/Axioms.lean
```

第一条命令用于加速首次构建。如果无法访问 mathlib 缓存，可跳过该命令并用 `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build` 从源码构建。只检查 21 点环筛选可运行 `lake build LeanPlayground.A36.Cycle21.Enumeration`。

[陈述检查](checks/Statements.lean) 直接使用 mathlib 的环图和矩阵指数核对完整分类、各环长族和代数时刻的结论。[公理检查](checks/Axioms.lean) 递归收集关键定理的依赖，出现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理即报错。有限枚举用 `decide +kernel`。两个超越数定理都提供了 Lean 源码。

可选的 `python3 checks/support_examples.py` 复现两组辅助向量，用来检验推广思路的局限。Lean 构建和公理检查都不依赖 Python。

## 背景材料

形式化从 A36 的两份中文分析稿出发，沿用了 21 点环的极值标记和 25 点环的理想相位计算。相关文献线索包括 [Godsil、Mullin 与 Roy](https://arxiv.org/abs/1301.5889)、[Cao 与 Zhu](https://arxiv.org/abs/2607.04207) 及 [Gray 等人](https://arxiv.org/abs/2607.28345)。[TrureTuring 的 21 点环条目](https://www.trureturing.org/knowledge/node/a623064605b1c3a10597081a1100e71ec5d0697680aca282f56561f7f405da0b/) 提供了另一条研究线索。本仓库中的 21 点环证书由 Lean 直接验证，无需下载其他项目的枚举数据。
