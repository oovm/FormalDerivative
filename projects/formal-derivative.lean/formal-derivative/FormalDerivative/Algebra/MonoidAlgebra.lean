import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# 幺半群代数上的权导子

对交换系数环 `R` 与取值为 `R` 的权重 `w`，在 `R[M]` 上按基向量线性延拓
`∂ [n] = w n • [n]`，得到幺半群代数上的线性映射。

权重必须取值于系数环：`ℓ` 的取值是加法群元素，只有落到 `R` 上才能作为标量使用。
Leibniz 律与基向量上的迭代公式随后给出。
-/

namespace FormalDerivative

/-- 幺半群代数上的线性自同态类型，用作权导子的载体。 -/
abbrev WeightedEnd (R M : Type*) [Semiring R] [Monoid M] : Type _ :=
  MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M

end FormalDerivative
