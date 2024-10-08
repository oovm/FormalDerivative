import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Separable

/-!
# 导子与域嵌入的相容性

正规闭包论证的第一步，也是迹/范数求导公式的唯一公共输入：

若 `E / F` 是有限可分扩张，`L` 是另一个 `F`-代数且带 `F`-相容的导子，
则每个 `F`-嵌入 `σ : E →ₐ[F] L` 与导子交换：

```
∂_L (σ z) = σ (∂_E z).
```

证明只用极小多项式与可分性，不需要 `E/F` 正规，也不需要原导子与任意导子对易：

* 在 `E` 中对 `f(z) = 0` 用链式法则，得 `f^{∂}(z) + f′(z) z′ = 0`；
* 在 `L` 中对 `f(σ z) = 0` 用链式法则，得 `f^{∂}(σ z) + f′(σ z) (σ z)′ = 0`；
* 因 `σ` 固定 `F`，两个 `f^{∂}` 项在 `σ` 下相同；相减得
  `f′(σ z) · ((σ z)′ − σ(z′)) = 0`；
* 可分性给出 `f′(σ z) ≠ 0`，故 `(σ z)′ = σ(z′)`。

这正是 §7 第 2 项要求先证的相容性；迹与范数公式随后由对嵌入之和／积求导得到。
-/

set_option maxHeartbeats 1600000

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxDerivCompatibility

open Polynomial
open scoped Differential

variable {F E L : Type*} [Field F] [Field E] [Field L]
variable [Algebra F E] [Algebra F L]
variable [Differential F] [Differential E] [Differential L]
variable [DifferentialAlgebra F E] [DifferentialAlgebra F L]

/-- **嵌入与导子交换**：对有限可分元 `z`，每个 `F`-嵌入 `σ : E →ₐ[F] L` 满足
`∂_L(σ z) = σ(∂_E z)`。 -/
theorem deriv_algHom_apply_eq (σ : E →ₐ[F] L) {z : E} (hz : IsSeparable F z) :
    (σ z)′ = σ z′ := by
  let f : F[X] := minpoly F z
  have hsep : f.Separable := hz
  have hz0 : aeval z f = 0 := minpoly.aeval F z
  have hσz0 : aeval (σ z) f = 0 := by
    rw [Polynomial.aeval_algHom_apply σ z f, hz0, map_zero]
  -- `E` 中的链式法则
  have hE : aeval z (Differential.mapCoeffs f) + aeval z (derivative f) * z′ = 0 := by
    have h := Differential.deriv_aeval_eq (A := F) (R := E) z f
    rw [hz0, map_zero] at h
    exact h.symm
  -- `L` 中的链式法则
  have hL : aeval (σ z) (Differential.mapCoeffs f) +
      aeval (σ z) (derivative f) * (σ z)′ = 0 := by
    have h := Differential.deriv_aeval_eq (A := F) (R := L) (σ z) f
    rw [hσz0, map_zero] at h
    exact h.symm
  -- 把 `E` 中的等式推到 `L`
  have hE' : aeval (σ z) (Differential.mapCoeffs f) +
      aeval (σ z) (derivative f) * σ z′ = 0 := by
    have h := congrArg σ hE
    simpa only [map_add, map_mul, map_zero, Polynomial.aeval_algHom_apply] using h
  -- 相减后用可分性消去 `f′(σ z)`
  have hBne : aeval (σ z) (derivative f) ≠ 0 :=
    hsep.aeval_derivative_ne_zero hσz0
  have hmul : aeval (σ z) (derivative f) * (σ z)′ =
      aeval (σ z) (derivative f) * σ z′ := by
    linear_combination hL - hE'
  exact mul_left_cancel₀ hBne hmul

end AxDerivCompatibility

end FormalDerivativeSchanuel
