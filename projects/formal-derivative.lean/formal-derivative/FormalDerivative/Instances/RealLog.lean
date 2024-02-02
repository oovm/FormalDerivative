import Mathlib.Analysis.SpecialFunctions.Log.Basic

import FormalDerivative.Foundation.LogMap

/-!
# 实对数

实对数是正实数乘法群到加法实数的对数形式映射，其定义域限制为正实数：
`Real.log` 在非正输入上不满足乘法加性。

指数律形态的对应物在特征零域上表现为多项式偏导，两者分属不同范畴：
实对数是数值函数，偏导是代数导子。
-/

namespace FormalDerivative

/-- 实数乘法实例的定义域：正实数。 -/
abbrev RealLogDomain : Type := { x : ℝ // 0 < x }

/-- 正实数在乘法下构成交换幺半群。 -/
instance : CommMonoid RealLogDomain where
  mul x y := ⟨x.1 * y.1, mul_pos x.2 y.2⟩
  one := ⟨1, zero_lt_one⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  mul_comm x y := Subtype.ext (mul_comm x.1 y.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)

/-- 正实数上的实对数作为对数形式映射。 -/
noncomputable def realLog : LogMap RealLogDomain ℝ where
  toFun x := Multiplicative.ofAdd (Real.log x.1)
  map_one' := by
    simp
  map_mul' := by
    intro x y
    change Multiplicative.ofAdd (Real.log (x.1 * y.1)) =
      Multiplicative.ofAdd (Real.log x.1) * Multiplicative.ofAdd (Real.log y.1)
    rw [Real.log_mul (ne_of_gt x.2) (ne_of_gt y.2)]
    rfl

end FormalDerivative
