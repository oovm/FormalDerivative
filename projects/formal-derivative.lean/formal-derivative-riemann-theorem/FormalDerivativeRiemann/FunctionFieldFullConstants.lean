import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import Mathlib.FieldTheory.RatFunc.IntermediateField

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 完整常数域条件

一般位置 Euler 乘积可以对任意有限可分扩张 `K/F(X)` 定义，但把它解释为
“几何连通的光滑射影曲线”的 ζ 函数时，需要 `F` 是 `K` 的完整常数域。
等价的常用代数条件是：`K` 中每个在 `F` 上代数的元素都来自 `F`。

对有限域 `F`，这也排除了 `K` 实际以更大有限域为常数域、从而使底域
`q^r+1` 与 Frobenius 幂和解释发生周期错位的情形。本文件只固定这一范围
条件并验证有理函数域，不把它误当成已经证明的几何连通性定理。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- `F` 在 `K` 中代数封闭：`K` 的每个 `F`-代数元都属于 `algebraMap F K` 的像。 -/
def FullConstantField : Prop :=
  ∀ x : K, IsAlgebraic F x → ∃ c : F, algebraMap F K c = x

theorem fullConstantField_iff_isIntegral :
    FullConstantField F K ↔
      ∀ x : K, IsIntegral F x → ∃ c : F, algebraMap F K c = x := by
  constructor
  · intro h x hx
    exact h x hx.isAlgebraic
  · intro h x hx
    exact h x (isAlgebraic_iff_isIntegral.mp hx)

/-- 有理函数域的常数域恰为 `F`。 -/
theorem fullConstantField_ratFunc (F : Type*) [Field F] :
    FullConstantField F (RatFunc F) := by
  intro x hx
  by_contra h
  push_neg at h
  have hne : ¬∃ c : F, x = RatFunc.C c := by
    rintro ⟨c, rfl⟩
    exact h c (by rw [RatFunc.algebraMap_eq_C])
  have htr : Transcendental F x := RatFunc.transcendental_of_ne_C x hne
  exact htr hx

end GeneralFunctionField
end FormalDerivativeRiemann
