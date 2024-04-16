# formal-derivative-fermat-theorem

费马型关系的实验包，用于检验“乘法与广义形式微分 → 加法相容性”路线。

## 路线

不使用 mathlib 的 Mason–Stothers 包装，而是在 F₁ 基座（自由交换幺半群的代数）上直接检验：

- 载体：`MonoidAlgebra R (Multiplicative (Fin 3 →₀ ℕ))`，三变量自由交换乘法对象；
- 形式导数：项目自己的 `weightedDerivation`，权重为线性权重 `w(e) = Σ e_i α_i`；
- 关系：`R = x^n + y^n - z^n`。

## 已实现

- `FermatF1.delta_var`：`δ(x_i) = α_i · x_i`；
- `FermatF1.delta_pow_eq`：`δ(x_i^n) = (n α_i) · x_i^n`；
- `FermatF1.delta_fermat`：等权重 `λ` 时 `δ(R) = n λ • R`；
- `FermatF1.fermatRelation_stable`：关系理想对任意 `λ` 稳定；
- `FermatF1.fermatQuotientDerivation_isDerivation`：商导子存在且仍是导子。

## 这个实验说明什么

“找到与关系相容的导子”不能排除任何解：等权重族对任意 `λ` 都稳定，
导后关系只是原关系的倍数。下一步需要引入能产生非退化信息的算子或高阶结构，
而不是继续在同一层重复相容性检查。

## 未主张

- 不构成整数费马大定理的证明；
- 不主张统一真加法已经建立；
- 不重复 mathlib 已实现的 Mason–Stothers 多项式费马结论。

## 构建

```
lake build
```
