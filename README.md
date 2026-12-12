# E17 · 反对称态的双向可蒸馏纠缠

[题面](https://openquantumproblems.com/p/E17) · [定理入口](LeanPlayground/E17/ResultsSummary.lean) · [独立题面检查](checks/E17.lean) · [证明导读](docs/E17.md)

令 $\alpha_d=(I-F)/(d(d-1))$，其中 $F$ 交换两方的寄存器。令 $D_d$ 为从独立的 $\alpha_d$ 输入经双向 LOCC 蒸馏 Bell 对的渐近速率，单位是每份输入的 ebit。

**已证明收敛，精确值仍未知。** 本分支在 Lean 中证明了以下无条件结论。$D_3$、一般 $D_d$ 和极限 $L$ 的数值尚未由上下界唯一确定。

| 量 | 本分支证明的结果 |
| --- | --- |
| $D_3$ | $\displaystyle 0.5255045858 < D_3 < \frac{\log_2(81/8)}5$，右端约为 $0.667970000577$ |
| $D_4$ | $\displaystyle 0.3546815935 < D_4 \le \frac{\log_2(24/5)}4$，右端约为 $0.565758601458$ |
| $D_d$，$d\ge3$ | $\displaystyle \frac{1.0838687468}{d-13/14}<D_d\le\log_2(1+2/d)$ |
| $D_d$ 的变化 | 从 $d=2$ 起单调不增 |
| $S_d=(d-1)D_d$ | 从 $d=2$ 起严格递增，且 $\displaystyle L-S_d>\frac1{30(d-1)(1+\ln(d-1))}$ |
| $\displaystyle L=\lim_{d\to\infty}dD_d$ | $\displaystyle L=\sup_{d\ge2} S_d,\qquad 1.0838687468<L\le\frac{2}{\ln 2}$ |

**下界**来自 [相干压缩协议](docs/E17-compression.md)。协议从同一批输入制备辅助 Bell 对。对 $2\le k<d$，记 $p=(k-1)/(d-1)$。任取 $0<r<(d-2)/(d-1)$ 都有

$$
D_d\ge\left(\sqrt{p(1-r)}+\sqrt{(1-p)r}\right)^2 D_k-h_2(r)-r\log_2(d-2).
$$

**三维上界**还给出[有限长度结论](LeanPlayground/E17/RefinedConverse.lean)。存在统一常数 $a>0$，满足 $a^5<81/8$。从 $n$ 份三维输入制备 $k$ 对 Bell 态时，任何有限轮协议的输出通过 Bell 投影测试的概率至多为 $a^n 2^{-k}$。此处证明了严格改进的存在性，没有给出 $a$ 的具体小数值。

**四维上界**来自[三副本比较](docs/E17-dimension-four.md)，严格低于原先的对数负性界 $\log_2(3/2)$。有限块的 Bell 测试概率至多为 $(24/5)^{n/4}2^{-k}$。

**固定误差**也有[输出长度界](LeanPlayground/E17/FixedError.lean)。对任意 $0\le\delta<1$，即使在固定输入的可达输出态闭包中，输出长度也满足 $k\le nR-\log_2(1-\delta)$。其中 $R$ 可以取对应维数的上述上界。

**这些方法还有多大差距？** 从 $D_2=1$ 开始任意次使用压缩公式，所推得的下界 $v$ 满足 $(d-1)v<1.113608495$。对每个 $d\ge3$，它与任何同时适用于行稀疏可分操作的上界之间，至少相差 $0.115/(d-1)$。这个结论只限制两种方法，不能把 $1.113608495$ 用作 $L$ 的上界。[压缩链与极限](docs/E17-chains.md) 给出证明和适用范围。

## 本地复核

工具链与 mathlib 均锁定到 `v4.36.0`。首次使用可运行 `lake exe cache get` 获取 mathlib 缓存。安装 Lean、Lake 和 Python 3 后，在仓库根目录运行

```bash
bash scripts/e17/check.sh
```

脚本执行完整构建、两组独立题面和公理检查，并用整数消元复核三维和四维比较的 22 个半正定矩阵。Lean 内核会独立验证所有矩阵证书。只检查相干压缩下界、统一估计和压缩链上确界可用 `bash scripts/e17/check-compression.sh`。所有检查均在本机运行。

## 证明导读

1. [速率、操作类与相关工作](docs/E17.md) 给出题面到 Lean 的对应关系。
2. [相干压缩和净速率](docs/E17-compression.md) 推导保留概率、误差、辅助成本和有理数证书。[早期有限批次协议](docs/E17-protocols.md) 另行证明逐维严格增长。
3. [第四矩和强逆界](docs/E17-converse.md) 从一个 $81\times81$ 局部矩阵推导任意副本数的界。[交换项与严格改进](docs/E17-refinement.md) 解释如何排除等号。
4. [四维区间](docs/E17-dimension-four.md) 解释如何用秩六的反对称支撑得到第三矩上界。
5. [二元联合信号](docs/E17-steering.md) 给出特定实振幅模型的精确优化结论。这个模型的上界不能用于任意 LOCC 协议。
6. [行稀疏可分操作](docs/E17-sparse.md) 给出另一个受限模型的精确解。它允许联合选择乘积 Kraus 算子，不能直接提供 LOCC 下界。
7. [压缩链与极限](docs/E17-chains.md) 解释逐维下界、两种方法的差距和有限维数据对极限的约束。
