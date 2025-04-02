import FormalDerivativeRiemann.FunctionFieldZeta

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# ζ 函数的对数导数与扩域点数（Euler 乘积侧识别）

由点数定义的 ζ 函数 `ZCser`（`FunctionFieldZeta`）满足

`u · Z_C'(u) / Z_C(u) = Σ_{r≥1} N_r u^r`，

即对数导数的第 `r` 个系数恰为 `F_{q^r}` 上的射影点数 `N_r`。这正是 Euler 乘积
`Z_C(u) = ∏_{闭点 P} (1 − u^{deg P})^{-1}` 的对数导数形式；本文件用形式幂级数陈述，
不需要收敛假设。

主要定理：

* `X_mul_derivative_ZCser_mul_inv`：`u Z_C'/Z_C = u · S'(u)`；
* `coeff_logDeriv_ZCser`：`[u^r] (u Z_C'/Z_C) = N_r`（`r ≥ 1`）。
-/

namespace FormalDerivativeRiemann

open PowerSeries
open scoped BigOperators

section LogDerivative

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- `Z_C` 的常数项为 `1`，故可逆。 -/
theorem isUnit_ZCser : IsUnit (ZCser (k := k) p) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_ZCser]
    exact isUnit_one)

/-- **Euler 乘积的对数导数**：`u Z_C'/Z_C = u · S'(u)`。 -/
theorem X_mul_derivative_ZCser_mul_inv (h2 : ringChar k ≠ 2) :
    PowerSeries.X * (d⁄dX (ZCser (k := k) p)) * (ZCser (k := k) p)⁻¹
      = PowerSeries.X * Sprime (k := k) := by
  have hZ : PowerSeries.constantCoeff (ZCser (k := k) p) ≠ 0 := by
    rw [constantCoeff_ZCser]
    norm_num
  rw [derivative_ZCser (k := k) p h2]
  calc PowerSeries.X * (Sprime (k := k) * ZCser (k := k) p)
        * (ZCser (k := k) p)⁻¹
      = PowerSeries.X * Sprime (k := k)
          * (ZCser (k := k) p * (ZCser (k := k) p)⁻¹) := by ring
    _ = PowerSeries.X * Sprime (k := k) * 1 := by
        rw [PowerSeries.mul_inv_cancel _ hZ]
    _ = PowerSeries.X * Sprime (k := k) := by ring

/-- **点数读数（Euler 乘积侧）**：`u Z_C'/Z_C` 的第 `r` 个系数是 `N_r`。 -/
theorem coeff_logDeriv_ZCser (h2 : ringChar k ≠ 2) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.coeff r
        (PowerSeries.X * (d⁄dX (ZCser (k := k) p)) * (ZCser (k := k) p)⁻¹)
      = (Nproj (k := k) p r : ℂ) := by
  rw [X_mul_derivative_ZCser_mul_inv (k := k) p h2]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [PowerSeries.coeff_succ_X_mul, coeff_Sprime (k := k) p h2 n]

end LogDerivative

end FormalDerivativeRiemann
