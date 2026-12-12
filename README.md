# Lean Playground

## A36 · 环上的连续时间量子行走

对环图 $C_n$ 的邻接矩阵 $A$，令 $U(t)=\exp(itA)$。从顶点 $j$ 出发，时刻 $t$ 在顶点 $i$ 的概率是 $|U(t)_{ij}|^2$。[A36](https://openquantumproblems.com/p/A36) 问哪些环长能使全部概率同时等于 $1/n$。

本项目证明了 **21 点、25 点、27 点环均不可能在任何实数时刻精确均匀混合**。25 和 27 是同一条素数幂定理的特例。对从 3 到 32 的全部环长，恰好 3 和 4 可以。

| 环长或范围 | 结论 | [Lean 定理](LeanPlayground/A36/Results.lean) |
| --- | --- | --- |
| 3 | $t=2\pi/9$ 时均匀 | `A36.mixing_three` |
| 4 | $t=\pi/4$ 时均匀 | `A36.mixing_four` |
| $n\ge 5$ 且为素数幂 | 不可能 | `A36.noMixing_primePow` |
| $n\ge 5$ 且为偶数 | 不可能 | `A36.noMixing_even` |
| 15、21、25 | 不可能 | `A36.noMixing15`、`A36.noMixing21`、`A36.noMixing25` |
| $3\le n<33$ | 当且仅当 $n=3$ 或 $4$ | `A36.mixing_iff_of_lt_33` |

**范围**　本项目尚未证明所有 $n\ge5$ 的一般猜想。上表未覆盖的最小环长是 $33=3\times11$。这些定理判定是否精确相等，不判定能否任意逼近均匀分布。这里不主张文献首创性。

## 如何阅读证明

从 [Results.lean](LeanPlayground/A36/Results.lean) 的 `A36.cycleGraph_noMixing` 开始。这条定理只使用 mathlib 的图、矩阵及指数函数。它通过 [CycleGraph.lean](LeanPlayground/A36/CycleGraph.lean) 把下面的定义转写为标准环图的表述。量词覆盖所有实数时刻和所有起点。

```lean
def NoMixing (n : ℕ) [NeZero n] : Prop :=
  ∀ (t : ℝ) (j : ZMod n), ∃ i : ZMod n, ‖transition n t i j‖ ^ 2 ≠ 1 / (n : ℝ)
```

[中文证明导读](docs/A36.md) 解释了从邻接矩阵到剩余域上零卷积的推导。关键思路是假设某个相位超越，选择让这个相位落在极大理想中的赋值环，把极大和极小赋值对应的项约化到剩余域。素数幂情形使用多项式在 1 处的重数界，21 点环则把 177,147 个标记筛到 12 个，再精确消元。最后只需两个相位的代数性即可应用盖尔丰德–施奈德定理。

| 路径 | 内容 |
| --- | --- |
| [Matrix](LeanPlayground/A36/Matrix.lean) · [Spectrum](LeanPlayground/A36/Spectrum.lean) · [Fourier](LeanPlayground/A36/Fourier.lean) | 矩阵指数、相位乘积、自相关判据 |
| [PrimePower](LeanPlayground/A36/PrimePower/) | 赋值环、极值支撑与稀疏多项式 |
| [Patterns](LeanPlayground/A36/Patterns/) · [Cycle21](LeanPlayground/A36/Cycle21/) | 筛选条件、位并行枚举及最后一个轨道的消元 |
| [Cycle25](LeanPlayground/A36/Cycle25/) · [OddGaps](LeanPlayground/A36/OddGaps.lean) | 理想平坦相位与谱间隙之比的无理性 |
| [Even](LeanPlayground/A36/Even.lean) · [Small](LeanPlayground/A36/Small.lean) | 偶数环的半圈对称、六点环消元和两个正例 |
| [Candidates](LeanPlayground/A36/Candidates.lean) · [Transcendence](LeanPlayground/A36/Transcendence.lean) | 将代数性结论用于真实演化，排除非零时刻 |
| [vendor/diaz](vendor/diaz/) | 盖尔丰德–施奈德定理的 Lean 证明、上游版本与许可证 |

## 构建与核验

安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。Lean 和 mathlib 均固定在 v4.36.0。

```sh
lake exe cache get
lake build
lake env lean checks/Statements.lean
lake env lean checks/Axioms.lean
```

第一条命令用于加速首次构建。如果无法访问 mathlib 缓存，可跳过该命令并用 `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build` 从源码构建。只检查 21 点环筛选可运行 `lake build LeanPlayground.A36.Cycle21.Enumeration`。

[陈述检查](checks/Statements.lean) 直接使用 mathlib 的环图和矩阵指数核对一般素数幂及 21、25、27 点环的结论。[公理检查](checks/Axioms.lean) 递归收集关键定理的依赖，出现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理即报错。有限枚举用 `decide +kernel`。最终非混合定理直接调用已证明的盖尔丰德–施奈德定理。

## 背景材料

形式化从 A36 的两份中文分析稿出发，沿用了 21 点环的极值标记和 25 点环的理想相位计算。相关文献线索包括 [Godsil、Mullin 与 Roy](https://arxiv.org/abs/1301.5889)、[Cao 与 Zhu](https://arxiv.org/abs/2607.04207) 及 [Gray 等人](https://arxiv.org/abs/2607.28345)。[TrureTuring 的 21 点环条目](https://www.trureturing.org/knowledge/node/a623064605b1c3a10597081a1100e71ec5d0697680aca282f56561f7f405da0b/) 提供了另一条研究线索。本仓库中的 21 点环证书由 Lean 直接验证，无需下载其他项目的枚举数据。
