import FormalDerivativeRiemann.FunctionFieldInfinityPlaceFiniteness
import Mathlib.RingTheory.PowerSeries.Log

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般函数域的按次数位置计数与 Euler 对数级数

有限图的全部位置都进入 Euler 乘积；无穷远图中只取真正位于 `X⁻¹ = 0`
上方的位置，避免把倒数图中对应有限 `X` 的点重复计入。

对每个次数 `d`，`placeCount F K d` 是次数为 `d` 的闭点总数。其第 `j` 个
Euler 对数导数系数为

`eulerB F K j = Σ_{d | j} d · placeCount F K d`。

这是

`Z(u) = ∏_P (1 − u^{deg P})^{-1}`

在形式幂级数层面的系数接口。本文件只建立该 Euler 侧对象及其 ODE；
与射影空间点计数 `N_r` 的等同由后续逐层计数证明。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open Polynomial PowerSeries IsDedekindDomain FormalDerivative Submodule.IsPrincipal
open scoped BigOperators Polynomial RatFunc nonZeroDivisors

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 真正位于无穷远点 `X⁻¹ = 0` 上方、且次数为 `n` 的位置。 -/
noncomputable def infinityZeroPlacesOfDegree (n : ℕ) : Set (InfinityPlace F K) :=
  {Q | infinityOverZero F K Q ∧ infinityDegree F K Q = n}

theorem finite_infinityZeroPlacesOfDegree (n : ℕ) :
    (infinityZeroPlacesOfDegree F K n).Finite := by
  apply Set.Finite.subset (finite_infinityPlacesOfDegree F K n)
  intro Q hQ
  exact hQ.2

noncomputable instance fintypeInfinityZeroPlacesOfDegree (n : ℕ) :
    Fintype (infinityZeroPlacesOfDegree F K n) :=
  (finite_infinityZeroPlacesOfDegree F K n).fintype

/-- 固定次数的全位置数：有限图位置加真正的无穷远位置。 -/
noncomputable def placeCount (n : ℕ) : ℕ :=
  Fintype.card (placesOfDegree F K n) +
    Fintype.card (infinityZeroPlacesOfDegree F K n)

/-- 第 `j` 个 Euler 对数导数系数 `Σ_{d | j} d · #P_d`。 -/
noncomputable def eulerB (j : ℕ) : ℂ :=
  ∑ d ∈ j.divisors, (d : ℂ) * (placeCount F K d : ℂ)

/-- Euler 对数级数 `Σ_{j≥1} B_j u^j / j`。 -/
noncomputable def placeLogSer : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => if j = 0 then 0 else eulerB F K j / (j : ℂ)

/-- 对数级数的导数系数 `B_{n+1}`。 -/
noncomputable def placeLogDerivShift : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => eulerB F K (n + 1)

theorem constantCoeff_placeLogSer :
    PowerSeries.constantCoeff (placeLogSer F K) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, placeLogSer, PowerSeries.coeff_mk]
  simp

theorem hasSubst_placeLogSer : HasSubst (placeLogSer F K) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_placeLogSer F K)

/-- `d/du placeLogSer = Σ_{n≥0} B_{n+1} u^n`。 -/
theorem derivative_placeLogSer :
    d⁄dX (placeLogSer F K) = placeLogDerivShift F K := by
  ext n
  rw [PowerSeries.coeff_derivative, placeLogSer, PowerSeries.coeff_mk,
    placeLogDerivShift, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

/-- 由 Euler 对数级数经指数得到的形式 ζ 级数。 -/
noncomputable def placeZetaSer : ℂ⟦X⟧ :=
  (PowerSeries.exp ℂ).subst (placeLogSer F K)

theorem constantCoeff_placeZetaSer :
    PowerSeries.constantCoeff (placeZetaSer F K) = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (a := placeLogSer F K) (constantCoeff_placeLogSer F K) (PowerSeries.exp ℂ)
  change MvPowerSeries.constantCoeff (placeZetaSer F K) = 1
  simpa [placeZetaSer] using h

/-- ζ 级数满足 Euler 乘积的微分方程 `Z' = (Σ B_{n+1}u^n) Z`。 -/
theorem derivative_placeZetaSer :
    d⁄dX (placeZetaSer F K) = placeLogDerivShift F K * placeZetaSer F K := by
  rw [placeZetaSer, PowerSeries.derivative_subst (hasSubst_placeLogSer F K),
    PowerSeries.derivative_exp, derivative_placeLogSer]
  ring

theorem isUnit_placeZetaSer : IsUnit (placeZetaSer F K) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_placeZetaSer]
    exact isUnit_one)

/-- `u Z'/Z = u · placeLogDerivShift`。 -/
theorem X_mul_derivative_placeZetaSer_mul_inv :
    PowerSeries.X * (d⁄dX (placeZetaSer F K)) * (placeZetaSer F K)⁻¹
      = PowerSeries.X * placeLogDerivShift F K := by
  have hZ : PowerSeries.constantCoeff (placeZetaSer F K) ≠ 0 := by
    rw [constantCoeff_placeZetaSer]
    exact one_ne_zero
  calc
    PowerSeries.X * (d⁄dX (placeZetaSer F K)) * (placeZetaSer F K)⁻¹
        = PowerSeries.X * (placeLogDerivShift F K * placeZetaSer F K)
            * (placeZetaSer F K)⁻¹ := by rw [derivative_placeZetaSer]
    _ = PowerSeries.X * placeLogDerivShift F K
        * (placeZetaSer F K * (placeZetaSer F K)⁻¹) := by ring
    _ = PowerSeries.X * placeLogDerivShift F K := by
      rw [PowerSeries.mul_inv_cancel _ hZ, mul_one]

/-- Euler 侧对数导数的第 `r` 个系数是 `eulerB r`（`r ≥ 1`）。 -/
theorem coeff_logDeriv_placeZetaSer {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.coeff r
        (PowerSeries.X * (d⁄dX (placeZetaSer F K)) * (placeZetaSer F K)⁻¹)
      = eulerB F K r := by
  rw [X_mul_derivative_placeZetaSer_mul_inv]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [PowerSeries.coeff_succ_X_mul, placeLogDerivShift, PowerSeries.coeff_mk]

end GeneralFunctionField
end FormalDerivativeRiemann
