# formal-derivative-fermat-theorem

费马型关系的实验包，用于检验“乘法与广义形式微分 → 加法相容性”路线。
所有与费马大定理有关的研究都在本包。

上下级关系：`formal-derivative-szpiro-theorem` 是本包的**上级理论包**——
数学上 Szpiro 六倍界包含有效 abc 并推出费马大定理，依赖方向是下级引入上级：
本包可以 require szpiro 用其结论推导费马特例与衍生结论，szpiro 永不依赖本包。
共享的除子基础设施在核心包 `FormalDerivative.Algebra.FunctionFieldPole`。

## 目录结构

```text
FormalDerivativeFermat/
  Foundations/      # F₁ 基座：Euler 导子、关系稳定性刻画、商导子
  FunctionField/    # 函数域主线：多项式排除、常数下降、高度界、S-单位、对照实验
  Counterexamples/  # 反例与边界：特征 p、其他域、有理函数域、纯不可分、有限域
  Integer/          # 整数侧：权重 abc、radical 成本、3-adic 递进
  Curves/           # 费马曲线：坐标环、不可约性、三次除子链、五次下降
  NumberField/      # 数域单位与高度
  Problem/          # 问题陈述与规范化
  Diagnostics/      # 诊断
  Checks/           # 公理与函数域审计
```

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

## 多项式费马排除（本项目 Wronskian 链）

`FormalDerivative.polynomial_fermat_no_nonconstant`：

> 特征零域上，若非零、互素的多项式 `A, B, C` 满足 `A^n + B^n = C^n` 且 `n ≥ 3`，
> 则三者全是常数。

证明不使用 mathlib 的 `Polynomial.abc`，而是使用本项目的
`polynomial_divRadical_dvd_wronskian` 与 `polynomial_abc_degree_of_wronskian_ne_zero`，
对三个循环排列分别取得度数不等式；`W = 0` 分支用互素 Wronskian 判据化为零导数。
仍使用 mathlib 的 Wronskian 次数上界与互素 Wronskian 判据。

## 特征 `p` 下存在非平凡解

`FormalDerivative.polynomial_fermat_char_p_counterexample`：

> 在特征 `p`（`p ≥ 3`）的域上，`X^p + 1^p = (X + 1)^p`，且 `X` 与 `1` 互素，
> 但 `X` 非常数。

因此 `polynomial_fermat_no_nonconstant` 的 `CharZero` 前提不可去掉：
在特征 `p` 下，加法关系确实允许非平凡解。

## 其他域上的反例

`FormalDerivativeFermat.Counterexamples.OtherFields`：

- `fermat_solvable_of_two_pow`：域中含非零的 `2` 的 `n` 次根时，
  `1^n + 1^n = z^n` 给出非平凡解。它覆盖 `ℚ(2^{1/n})`、`ℂ`、`ℝ`
  以及 `2` 恰好是 `n` 次幂的有限域。
- `fermat_solvable_of_surjective_pow`：若 `n` 次幂映射满射，且存在
  `x^n ≠ z^n`，则可解出非零的 `y`。
- `fermat_solvable_char_p`：特征 `p`（`p` 为奇素数）的域上，
  Frobenius 给出 `1^p + 1^p = 2^p` 的非平凡解。
- `complex_fermat_solvable`、`real_fermat_solvable`：`ℂ`、`ℝ` 上的特化。

`FormalDerivativeFermat.Counterexamples.RationalFunction`：

- `ratFunc_X_not_const`、`ratFunc_C_mul_X_not_const`：`X` 与非零常数倍的 `X`
  不是常数。
- `ratFunc_fermat_solvable_scaled`：任意常数解整体乘以 `X`，得到 `K(t)` 上的解。
- `complexRatFunc_fermat_solvable`、`realRatFunc_fermat_solvable`：
  `ℂ(t)`、`ℝ(t)` 上费马方程有解，因此域版本不成立。

这说明 `polynomial_fermat_no_nonconstant` 的“互素”假设不可去掉：
Mason–Stothers 排除的是互素多项式解，而不是域中的全部解。

## 有理函数域的常数下降

`FormalDerivativeFermat.FunctionField.ConstantDescent`：

- `polynomial_fermat_primitive`：约去 `gcd A B` 后仍满足费马方程，且前两项互素。
- `polynomial_projective_constant`：特征零、`n ≥ 3` 时，多项式解的 `A / C` 与
  `B / C` 都是常数。证明消费本项目的 `polynomial_fermat_no_nonconstant`，
  不调用 mathlib 的 Mason–Stothers 总定理。
- `ratFunc_projective_constant`：`K(t)` 上 `u^n + v^n = 1` 的 `u, v` 必为常数
  （清分母后套用上一条）。
- `ratFunc_fermatTriple_projective_constant`、`ratFunc_fermatTriple_not_projectively_nonconstant`：
  `K(t)` 上的非零解射影坐标必为常数，因此不存在射影非常数解。

这解释了 `ℂ(t)`、`ℝ(t)` 上的乘 `X` 解：它们是常数射影点的整体缩放，不是新的
射影非常数解。`ℚ(t)` 上因 `ℚ` 本身无非平凡解，故连非零解也没有；后者依赖经典
FLT 基线，本包不重证。

## 费马曲线坐标环与切向导子

`FormalDerivativeFermat.Curves.FermatCurveField` 先完成 F4 的坐标环部分：

- `curveRelation`：`u^n + v^n - 1`；
- `curveDerivation`：`D(u) = v^(n-1)`，`D(v) = -u^(n-1)`；
- `curveDerivation_relation`：`D(u^n + v^n - 1) = 0`；
- `curveWronskian_eq`：`W = -(u^n + v^n)`，从而 `curveWronskian_add_one` 给出
  `W + 1 = -(u^n + v^n - 1)`，即在坐标环商中 `W = -1`；
- `curveRelation_stable` 与 `curveQuotientDerivation_isDerivation`：关系理想稳定，
  导子下降到商环。

进一步地：

- `curveEval` 在 `(1,0)` 处求值，证明关系真理想不是全集，因此坐标环商非平凡；
- `curveWronskian_quotient_eq_neg_one`：`W` 在商中的像为 `-1`；
- `curveWronskian_quotient_ne_zero`、`curveWronskian_quotient_isUnit`：`W` 在商中非零且可逆。

`Experiments.FermatCurveIrreducible` 进一步证明：

- `fermatCubicOverRatFunc_no_root`：`v^3 + (u^3 - 1)` 在 `K(u)` 中没有根。
  若有根，F3 的常数下降迫使 `u = RatFunc.X` 为常数，矛盾；`v = 0` 分支由
  `X^3 = 1` 的次数矛盾排除。
- `fermatCubicOverRatFunc_irreducible`：该三次多项式在 `K(u)` 上不可约。

进一步地，`fermatCubicOverPolynomial` 把同一多项式放在 `K[u][v]` 中：

- `fermatCubicOverPolynomial_monic`：它是首一的；
- `fermatCubicOverPolynomial_map`：映射到 `K(u)` 后正是 `fermatCubicOverRatFunc`；
- `fermatCubicOverPolynomial_irreducible`：由 `Monic.irreducible_of_irreducible_map`
  （Gauss 提升）得到它在 `K[u][v]` 中不可约。

进一步地，`curveEquiv` 把 `MvPolynomial (Fin 2) K` 识别为 `Polynomial (Polynomial K)`，
`curveEquiv_curveRelation_three` 把 `u^3 + v^3 - 1` 送到 `fermatCubicOverPolynomial`。
由此把素理想转移到坐标环商，得到：

- `curveRelation_span_isPrime_three`：`n = 3` 时费马关系生成的理想是素理想；
- `curveQuotient_isDomain_three`：`K[u,v]/(u^3+v^3-1)` 是整域。

`Experiments.FermatCurveFunctionField` 进一步取坐标环商的分式域：

- `CurveFunctionField`：`FractionRing (K[u,v]/(u^3+v^3-1))`；
- `curveU`、`curveV`：分式域中的两个坐标；
- `curveU_pow_add_curveV_pow`：`u^3 + v^3 = 1`；
- `curveU_not_const`、`curveV_not_const`：`u, v` 都不是常数；
- `curveU_curveV_projectivelyNonconstant`：`(u,v)` 射影非常数；
- `curveWronskian_functionField_ne_zero`：切向 Wronskian 的像在分式域中非零
  （它在坐标环中是单位）；
- `curveU_ne_zero`、`curveV_ne_zero`：两个坐标在分式域中非零；
- `curveDerivation_u_functionField_ne_zero`、
  `curveDerivation_v_functionField_ne_zero`：`D(u)=v^2`、`D(v)=-u^2` 的像
  在分式域中非零。

最后，`FermatCurveWitness` 把上述反例打包：

- `u`、`v`：函数域中的坐标；
- `relation`：`u^3 + v^3 = 1`；
- `projectivelyNonconstant`：射影非常数；
- `wronskian` 与 `wronskian_ne_zero`：非零 Wronskian。

`fermatCurveWitness_exists` 证明这样的反例存在。导子本身仍在坐标环上定义；
显式延拓到分式域仍待下一步。

## 稳定的权重只能是等权重

`FormalDerivativeFermat.fermatRelation_stable_iff_equal_weights`：

> 在无零因子交换环上，若 `n ≠ 0` 且 `(n : R) ≠ 0`，则费马关系理想在
> `δ_α` 下稳定当且仅当 `α 0 = α 1 = α 2`。

证明只用系数提取：乘以任意 `h` 后，`h · R` 在 `x^n`、`y^n` 处的系数都是
`h` 在 `1` 处的系数，在 `z^n` 处是它的相反数；而 `δ(R)` 在这三处分别是
`n α_0`、`n α_1`、`-n α_2`。比较系数并用 `(n : R) ≠ 0` 消去即得。
特征零域上的特化见 `fermatRelation_stable_iff_equal_weights_of_charZero`。
`n = 0` 时关系退化为 `1`，任意权重都稳定（`fermatRelation_stable_zero`），
所以 `n ≠ 0` 不能去掉。

## 对照实验（函数域）

三项实验分别只改动费马条件的一处：把指数拆开、把一项固定为常数、允许等式留下小余项。
它们说明这些题适合作对照；其中平方立方差另给出可搬运的加权恒等式（见下），
而广义费马与 Catalan 的排除目前仍走多项式根基链，不等于已在纯形式乘法底座上完成证明。

### 一个关系、两个权重（形式乘法底座）

`FormalDerivativeFermat.Integer.WeightedLog` 把“证明是否落在形式乘法底座上”写成可检验的恒等式。
取关系 `F = X^3 - Y^2`，任取在非零元素上满足 `ℓ(ab) = ℓ(a) + ℓ(b)` 的权重，定义

- `weightGap ℓ X Y = 3 ℓ(X) - 2 ℓ(Y)`（`Ξ_ℓ`，只用乘法与幂）；
- `weightedMul ℓ a = a * ℓ(a)`（`D_ℓ`）；
- `relationDefect ℓ X Y F = D_ℓ(X^3) - D_ℓ(Y^2) - D_ℓ(F)`（`Δ_ℓ`）。

`weighted_relation_identity` 给出 `Y^2 Ξ_ℓ = F(ℓ(F) - 3ℓ(X)) + Δ_ℓ`：
只用乘法律与关系本身，不对减号求导，也不预设实际算术 `F₁` 存在。
`log_pow_of_mul` 说明任何乘法权重都满足正幂律，从而进入该恒等式。

在同一组 `X = t^2 + 1`、`Y = t^3 + (3/2)t`、`F = 1 + (3/4)t^2` 上：

- `degWeight`（`ℓ = deg`）：`example_deg_gap : Ξ_ℓ = 0`，
  `example_deg_defect : Δ_ℓ = 4F`，`example_deg_defect_ne_zero : Δ_ℓ ≠ 0`。
  乘法权重完全合法，却看不见相减后留下的二次项。
- `logWeight D`（`ℓ = Dg/g`，`D` 为特征零域上的任意导子）：
  `logWeight_defect_zero : Δ_ℓ = 0`，`logWeight_cleared` 给出
  `Y(3X'Y - 2XY') = XF' - 3X'F`；`example_dsW_ne_zero` 表明同一对多项式在此权重下 `Ξ_ℓ ≠ 0`。

`Δ_ℓ` 可以算错也可以算对：`deg` 与 `g'/g` 分别给出反例与正例。
注意 `deg F ≥ m + 1` 的数量界还要用普通导子降低次数（见下一小节），
它不是形式乘积律赠送的信息。

### Davenport–Stothers 平方立方差

`FormalDerivativeFermat.FunctionField.DavenportStothers`：

- `dsW`：清分母量 `W = 3 X' Y - 2 X Y'`；
- `dsW_identity`：`Y * W = X * F' - 3 X' * F`，其中 `F = X^3 - Y^2`；
- `ds_deg_lower_of_W_ne_zero`：`deg X = 2m`、`deg Y = 3m`、`m > 0`、`W ≠ 0` 时，
  `deg(X^3 - Y^2) ≥ m + 1`；
- `ds_deg_of_W_eq_zero`：`W = 0` 且余项非零时，`deg(X^3 - Y^2) = 6m`；
- `ds_deg_lower`：合两分支，不假设 `W ≠ 0`，直接得到 `deg(X^3 - Y^2) ≥ m + 1`。

这一节是上一小节对数导数权重的多项式模型：`dsW` 是 `Ξ_{g'/g}` 的清分母形式，
`dsW_identity` 就是 `logWeight_cleared` 的特化；最后的次数下界额外使用
`natDegree_derivative_le`。

验收样例（`ℚ[t]`）：`X = t^2 + 1`、`Y = t^3 + (3/2)t` 的余项为 `1 + (3/4)t^2`、
`W = -3 ≠ 0`，在 `m = 1` 处下界取等；`X = t^2`、`Y = 2t^3` 的 `W = 0` 而余项 `-3t^6` 非零，
说明“余项非零”本身不能充当微分非退化证书。两项均由 `Polynomial.funext`
在 `ℚ` 上逐点求值验证。

### 广义费马方程

`FormalDerivativeFermat.FunctionField.GeneralizedFermat`：

- `generalized_fermat_no_nonconstant`：`X^p + Y^q = Z^r`，`p, q, r ≥ 2`，
  `X, Y` 互素，且 `1/p + 1/q + 1/r ≤ 1` 时，`X, Y, Z` 全是常数。

证明走本项目的 Wronskian–根基链：取 `A = X^p`、`B = Y^q`、`C = -Z^r`，
三个循环排列各给出 `deg + 1 ≤ deg rad(ABC)`，于是
`H + 1 ≤ deg X + deg Y + deg Z ≤ H(1/p + 1/q + 1/r)`，其中 `H` 是 `A, B, C` 的最大次数。
`(2,3,6)` 恰在等号处仍被 `+1` 排除；`(2,2,2)` 不满足预算，确有勾股型解
`(t^2 - 1)^2 + (2t)^2 = (t^2 + 1)^2`。全部工作在特征零函数域 `K[t]`，
不是整数广义费马或 Beal 猜想的证明。

### 函数域 Catalan

`FormalDerivativeFermat.FunctionField.CatalanFunctionField`：

- `catalan_no_nonconstant`：`X^p - Y^q = 1`，`p, q ≥ 2` 时 `X, Y` 全是常数。

常数项不贡献任何素因子，Mason 链收紧为
`H + 1 ≤ deg rad(XY) ≤ deg X + deg Y ≤ H/p + H/q ≤ H`，对一切 `p, q ≥ 2` 矛盾。
整数对照 `3^2 - 2^3 = 1` 说明迁移断在“求导降低次数”这一独立上界：
整数上的乘法权重没有自动对应的大小界。

## 这个实验说明什么

“找到与关系相容的导子”不能排除任何解：等权重族对任意 `λ` 都稳定，
导后关系只是原关系的倍数；而稳定性又只允许等权重。
因此下一步必须引入能产生非退化信息的算子或高阶结构，
而不是继续在同一层重复相容性检查。

## 未主张

- 不构成整数费马大定理的证明；
- 不构成整数 Catalan、整数广义费马或 Beal 猜想的证明；三个对照实验的全部结论在特征零函数域 `K[t]` 内；
- 不主张统一真加法已经建立；
- 不重复 mathlib 已实现的 Mason–Stothers 多项式费马结论。

## 构建

```
lake build
```
