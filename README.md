# E17 · 反对称态的双向可蒸馏纠缠

[题面](https://openquantumproblems.com/p/E17) · [定理入口](LeanPlayground/E17/ResultsSummary.lean) · [独立题面检查](checks/E17.lean) · [证明导读](docs/E17.md)

令 $\alpha_d=(I-F)/(d(d-1))$，其中 $F$ 交换两方的寄存器。令 $D_d$ 为从独立的 $\alpha_d$ 输入经双向 LOCC 蒸馏 Bell 对的渐近速率。单位是每份输入的 ebit。

**当前进展**　Lean 已验证下列区间与严格不等式。$D_3$、一般 $D_d$ 和极限 $L$ 的精确数值仍未确定。

| 量 | 本分支证明的结果 |
| --- | --- |
| $D_3$ | $\displaystyle \frac{92}{183}\le D_3\le\frac{\log_2(81/8)}{5}$，约为 $[0.502732,0.667970]$ |
| $D_d$，$d\ge4$ | $\displaystyle \frac{2079}{2066(d-1)}\le D_d\le\log_2(1+2/d)$ |
| $(d-1)D_d$ | 从 $d=2$ 起严格递增。任何有限维度都达不到它的上确界 |
| $\displaystyle L=\lim_{d\to\infty}dD_d$ | $\displaystyle L=\sup_{d\ge2}(d-1)D_d,\qquad\frac{2079}{2066}<L\le\frac{2}{\ln 2}$ |

下界来自有限轮协议。协议从同一批输入中制备所需的辅助纠缠。三维上界还给出有限块估计。若用 $n$ 份三维输入制备 $k$ 对 Bell 态，输出通过理想 Bell 投影测试的概率至多为 $(81/8)^{n/5}2^{-k}$。

## 本地复核

工具链与 mathlib 均锁定到 `v4.36.0`。首次使用可用 `lake exe cache get` 获取 mathlib 缓存。已安装 Lean、Lake 和 Python 3 后，在仓库根目录运行

```bash
bash scripts/e17/check.sh
```

脚本执行 `lake build`、`lake env lean checks/E17.lean` 和独立整数消元。第四矩证书的全部矩阵等式由 Lean 内核检查。Python 脚本不参与 Lean 证明。

## 阅读顺序

1. [速率、操作类与相关工作](docs/E17.md) 给出题面到 Lean 的对应关系。
2. [有限轮协议与严格增长](docs/E17-protocols.md) 解释如何选择保留的子空间，以及如何结算辅助 Bell 对。
3. [第四矩和强逆界](docs/E17-converse.md) 从一个 $81\times81$ 局部矩阵推导任意副本数的界。
4. [行稀疏可分操作](docs/E17-sparse.md) 给出一个受限模型的精确解。该模型允许联合选择乘积 Kraus 算子，不能直接提供 LOCC 下界。

## 单列的研究笔记

[相干压缩的纸面推导](docs/E17-compression.md) 讨论一种更高产量的协议。对应的 [Lean 数值推论](LeanPlayground/E17/MergeImplication.lean) 明确依赖尚未形式化的 `Transition`。它独立于上面的无条件定理，可用 `bash scripts/e17/check-compression.sh` 单独核对。
