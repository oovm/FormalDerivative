import Mathlib.Data.Real.Basic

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
