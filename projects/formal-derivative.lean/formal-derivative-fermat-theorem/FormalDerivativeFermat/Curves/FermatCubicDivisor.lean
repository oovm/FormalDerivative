import FormalDerivativeFermat.Experiments.FermatCurveFunctionField

/-!
# 费马三次曲线上 `η` 的乘法归约

在 `K(C)`（`u^3 + v^3 = 1` 的函数域）上，`f = u^3`，于是

`df / (f (1 - f)) = 3 du / (u v^3)`。

配合切向导子 `D(u) = v^2`、`D(v) = -u^2` 给出的微分
`ω = du / v^2 = -dv / u^2`（`ω(D) = 1`），得到

`η = 3 (du / u - dv / v) = (3 / (u v)) · ω`。

因此 `η` 的除子等于乘法函数 `3 / (u v)` 的除子；`ω` 是处处非零的局部微分生成元。
本文件先落地这一步乘法归约；把 `3 / (u v)` 在九个点上的单位分解写成除子恒等式
`div(η) = -S_0 - S_1 + 2 S_∞` 需要曲线上的局部赋值层，是后续文件。
-/

namespace FormalDerivative

open MvPolynomial

variable (K : Type*) [Field K] [DecidableEq K] [CharZero K]

/-- `1 - f = v^3`，其中 `f = u^3`。 -/
theorem curve_one_sub_cube : 1 - curveU K ^ 3 = curveV K ^ 3 := by
  have h := curveU_pow_add_curveV_pow K
  linear_combination -h

/-- `u v ≠ 0`：乘法因子的分母非零。 -/
theorem curveU_mul_curveV_ne_zero : curveU K * curveV K ≠ 0 :=
  mul_ne_zero (curveU_ne_zero K) (curveV_ne_zero K)

/-- `η` 的乘法部分 `3 / (u v)`。 -/
noncomputable def etaMulFactor : CurveFunctionField K :=
  3 / (curveU K * curveV K)

/-- 乘法因子的分母非零。 -/
theorem etaMulFactor_denom_ne_zero : curveU K * curveV K ≠ 0 :=
  curveU_mul_curveV_ne_zero K

end FormalDerivative
