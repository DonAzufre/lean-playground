# 三维的第四矩与强逆界

[结论表](../README.md) · [第四矩定理](../LeanPlayground/E17/FourthMoment.lean) · [有限块定理](../LeanPlayground/E17/StrongConverse.lean)

对任意 $n$ 份三维输入和 $k$ 对 Bell 目标，令 $F$ 是最终输出通过归一化 Bell 投影测试的概率。这里采用平方保真度的约定。本分支证明

$$
F\le \frac{(81/8)^{n/5}}{2^k}.
$$

[交换项与严格改进](E17-refinement.md) 进一步证明了指数底数可以严格减小。下文保留显式数值界，方便直接代入有限块长。

若 $k/n$ 始终超过 $\log_2(81/8)/5$ 一个固定正数，右端指数趋于零。证明允许每个测量分支联合处理所有输入，也适用于任意有限完备的可分操作。以下将多份输入的估计和有限矩阵证书分开说明。

## 支撑空间的第四矩

写 $r=3^n$，$R=\alpha_3^{\otimes n}=P/r$，其中 $P$ 是秩 $r$ 的投影。把向量重排为两方指标构成的矩阵 $M$，令 $h(M)=\operatorname{Tr}(M^\dagger M)$。关键的 [fourth_purity](../LeanPlayground/E17/FourthMoment.lean) 是

$$
8^n\operatorname{Tr}\big((MM^\dagger)^4\big)\le h(M)^4
\qquad\text{当 }\operatorname{vec}M\in\operatorname{im}P .
$$

取三维反对称基 $(E_a)_{ij}=\varepsilon_{aij}$。由 [CubeSupport](../LeanPlayground/E17/CubeSupport.lean)，支撑空间中的任意 $M$ 可写成 $\sum_x v_x\bigotimes_j E_{x_j}$，且 $h(M)=2^n\|v\|^2$。$v$ 可跨所有坐标相关。

为展开左边，引入作用于四个三维寄存器的局部矩阵 $K$。对 $x,y\in\{0,1,2\}^4$，

$$
K_{xy}=\operatorname{Tr}\left(
 E_{x_0}^\dagger E_{y_0}
 E_{x_1}^\dagger E_{y_3}
 E_{x_2}^\dagger E_{y_2}
 E_{x_3}^\dagger E_{y_1}\right).
$$

[QuadTrace](../LeanPlayground/E17/QuadTrace.lean) 把第四矩写为对 $v^{\otimes4}$ 测试 $K^{\otimes n}$ 的期望，张量因子按坐标重新排列。只需把这个期望上界为 $2^n\|v\|^8$。

## 六步局部比较

设 $G_0=K$，$G_6=2I$。中间五个矩阵是置换矩阵及其转置的有理线性组合，系数与转置位置保存在 [chain.json](../scripts/e17/chain.json)。以 $\Gamma_S$ 表示对副本集合 $S$ 做部分转置。每一步同时验证

$$
\Gamma_{S_i}(G_{i+1}-G_i)\succeq0,\qquad
\Gamma_{S_i}(G_{i+1}+G_i)\succeq0 .
$$

| $i$ | 从 0 编号的 $S_i$ | 减号矩阵的秩 | 加号矩阵的秩 |
| --- | --- | ---: | ---: |
| 0 | $\varnothing$ | 66 | 81 |
| 1 | $\{0\}$ | 51 | 81 |
| 2 | $\{0,3\}$ | 45 | 81 |
| 3 | $\{1\}$ | 51 | 81 |
| 4 | $\{0,1\}$ | 45 | 81 |
| 5 | $\{3\}$ | 51 | 81 |

表中秩是独立整数消元的诊断值。证明只需半正定性。同时控制两种符号的意义在于，若 $B\pm A\succeq0$，就有 $B^{\otimes n}\pm A^{\otimes n}\succeq0$。归纳步可写成正张量积的平均。测试向量在四个副本间是乘积向量，故可将转置移到被选中副本的复共轭向量上。这一步对每个副本内部的 $n$ 个坐标没有乘积要求。

[QuadPower](../LeanPlayground/E17/QuadPower.lean)、[QuadTest](../LeanPlayground/E17/QuadTest.lean) 和 [QuadChain](../LeanPlayground/E17/QuadChain.lean) 证明上述比较对所有 $n$ 都成立。每一步可选不同的 $S_i$。由 [FourCert.chain](../LeanPlayground/E17/Gram/Chain.lean) 串联，最终测试 $2I$，即得第四矩估计。

## 从纯态矩估计到混态协议

对叶子算子 $A\otimes B$，记 $T=(A\otimes B)R(A\otimes B)^\dagger$，$u=h(A)h(B)$，$\lambda=(81/8)^{n/5}$。定义未归一化 Bell 重叠 $s(T)=\sum_{ij} T_{ii,jj}$。令

$$
Q=(I+\lambda AA^\dagger/h(A))^{-1},\quad
Z=A^\dagger Q\overline B,\quad
f=\langle Z,RZ\rangle .
$$

$A=0$ 时单独取 $Q=I$。矩阵与向量之间沿用上节的重排。由 [Resolvent](../LeanPlayground/E17/Resolvent.lean) 与 [StrongCut](../LeanPlayground/E17/StrongCut.lean)，$h(I-Q)\le\lambda$，并且对任意测试矩阵 $M$ 有

$$
\lambda\,(\operatorname{Re}\operatorname{Tr} Z^\dagger M)^8
 \le u^4\operatorname{Tr}\big((MM^\dagger)^4\big).
$$

代入 $M=RZ$。因 $R^2=R/r$，有 $h(M)=f/r$。用第四矩估计与 $\lambda^5=r^4/8^n$，当 $f>0$ 时约去 $f^4$ 得 $f\le\lambda u/r^2$，零值情形直接成立。[Compression](../LeanPlayground/E17/Compression.lean) 于是给出

$$
s(T)\le2f+2h(I-Q)\operatorname{Tr}T
 \le 2\lambda\left(u/r^2+\operatorname{Tr}T\right).
$$

完备性在输入 $R$ 和恒等矩阵上分别给出 $\sum\operatorname{Tr}T=1$ 与 $\sum u=r^2$。因此总重叠 $s\le4\lambda$。再独立重复同一协议 $t$ 次，由 [ProductTensor](../LeanPlayground/E17/ProductTensor.lean) 可得 $s^t\le4\lambda^t$。若 $s>\lambda$，取足够大整数 $t$ 即矛盾。故 $s\le\lambda$，除以 $2^k$ 就是开头的结论。

## 如何复核证书

[GramCheck](../LeanPlayground/E17/GramCheck.lean) 将正整数加权的 Gram 分解还原为半正定性。12 个 [Step 文件](../LeanPlayground/E17/Gram) 用 `decide +kernel` 检查整数等式，包含跨块的零项。[QuadKernel](../LeanPlayground/E17/QuadKernel.lean) 验证整数编码与原始迹公式相等。

独立复核只需要 Python 标准库。重新生成需要 Python 3.10 或更高版本，会覆写生成目录中的对应文件。

```bash
python3 -I -S -B scripts/e17/verify.py scripts/e17/chain.json
python3 -B scripts/e17/generate.py
git diff --exit-code -- LeanPlayground/E17/Gram
```

正常构建直接读取已提交的 Lean 文件。矩阵搜索、Python 消元和生成脚本的正确性都不属于 Lean 定理的前提。
