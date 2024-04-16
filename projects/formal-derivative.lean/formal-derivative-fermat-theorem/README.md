# formal-derivative-fermat-theorem

费马型方程的实验包，用于检验“乘法与广义形式微分 → 加法相容性”路线在具体问题上的表现。

## 已实现

`FormalDerivative.polynomial_fermat_no_nonconstant`：

> 特征零域 `K` 上，若非零、互素的多项式 `A, B, C` 满足
> `A ^ n + B ^ n = C ^ n` 且 `n ≥ 3`，则 `A, B, C` 全是常数。

证明直接使用 Mason–Stothers（`FormalDerivative.polynomial_abc`）：

- 对 `A ^ n + B ^ n + (-(C ^ n)) = 0` 应用度数不等式；
- 若最大次数 `d > 0`，则 `n * d + 1 ≤ deg rad(A^n B^n C^n) ≤ 3 * d`，与 `n ≥ 3` 矛盾；
- 否则三项导数全为零，特征零下即为常数。

本文件不排除常数解（取决于系数域），也不主张整数费马大定理的新证明。

## 未主张

- 未建立整数上的加法相容导子或整数费马证明；
- 未证明权重对整族三元组的统一存在性或足够小；
- 未把本包结论接入真加法的全局理论。

## 构建

```
lake build
```

公理审计入口为 `FormalDerivativeFermat.Checks.Axioms`。
