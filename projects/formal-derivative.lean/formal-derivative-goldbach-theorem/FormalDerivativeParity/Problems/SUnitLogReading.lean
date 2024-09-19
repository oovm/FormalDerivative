import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# `S`-单位方程的最短模型：`ℚ(√5)` 中的 `u + v = 1`

取黄金单位与其共轭

    u = (1 + √5) / 2,    v = (1 - √5) / 2.

在 `ℚ(√5)` 的整数环 `ℤ[(1+√5)/2]` 中，`u` 与 `v = -u⁻¹` 都是单位，所以
它们的全部有限素位读数都是零；但 `u + v = 1` 是一条非平凡的加法关系。
选定实嵌入后，`log |u| = -log |v| ≠ 0`：有限位只看见支撑，无穷位看见单位大小。

本模块形式化实嵌入侧的恒等式：`u + v = 1`、`u v = -1`、`u > 0 > v`，
以及 `log |u| = -log |v|`。`ℚ(√5)` 整数环上的“全部有限位读数为零”
需要该整数环的具体模型；本包未在此构造，故明确留作接口，不冒充已证。
-/

namespace FormalDerivativeParity

/-- `ℚ(√5)` 中的黄金单位。 -/
noncomputable def goldenUnit : ℝ := (1 + Real.sqrt 5) / 2

/-- 黄金单位的共轭。 -/
noncomputable def goldenConjugate : ℝ := (1 - Real.sqrt 5) / 2

/-- `u + v = 1`：一条非平凡的加法关系。 -/
theorem golden_add : goldenUnit + goldenConjugate = 1 := by
  unfold goldenUnit goldenConjugate
  ring

/-- `u v = -1`：两者互为负倒数，故在整数环中都是单位。 -/
theorem golden_mul : goldenUnit * goldenConjugate = -1 := by
  unfold goldenUnit goldenConjugate
  have h : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem goldenUnit_pos : 0 < goldenUnit := by
  unfold goldenUnit
  positivity

theorem goldenConjugate_neg : goldenConjugate < 0 := by
  unfold goldenConjugate
  have h : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- 实嵌入下的乘法对数在 `u` 与 `v` 上取相反的非零值：
`log |u| = -log |v|`。 -/
theorem golden_log_abs :
    Real.log |goldenUnit| = - Real.log |goldenConjugate| := by
  have hu : |goldenUnit| = goldenUnit := abs_of_pos goldenUnit_pos
  have hv : |goldenConjugate| = goldenUnit⁻¹ := by
    rw [abs_of_neg goldenConjugate_neg]
    have hu0 : goldenUnit ≠ 0 := ne_of_gt goldenUnit_pos
    apply mul_right_cancel₀ hu0
    rw [inv_mul_cancel₀ hu0]
    nlinarith [golden_mul]
  rw [hu, hv, Real.log_inv]
  ring

/-- 该对数非零：`u > 1`，故 `log |u| > 0`。 -/
theorem golden_log_pos : 0 < Real.log |goldenUnit| := by
  rw [abs_of_pos goldenUnit_pos]
  apply Real.log_pos
  unfold goldenUnit
  have h : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

end FormalDerivativeParity
