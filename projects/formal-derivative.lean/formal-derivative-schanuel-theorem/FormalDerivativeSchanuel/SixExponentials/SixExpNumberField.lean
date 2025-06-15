import FormalDerivativeSchanuel.SixExponentials.SixExpContradiction
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# 六指数定理：数域数据的整性传递

第三十八个逻辑块：把复数子域 `E ⊆ ℂ` 上的整性判定搬进 `E` 内部。

`IsIntegral ℤ x`（`x : E`）与 `IsIntegral ℤ ((x : ℂ))` 等价。正向由
`IsIntegral.map` 给出；反向需要把包含映射 `E → ℂ` 看成 `ℤ`-代数同态
`intVal`，再用 `isIntegral_algHom_iff`。
-/

open Polynomial

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 子域到复数的包含映射，作为 `ℤ`-代数同态。 -/
noncomputable def intVal (E : IntermediateField ℚ ℂ) : E →ₐ[ℤ] ℂ where
  toFun x := (x : ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    show ((algebraMap ℤ E r : E) : ℂ) = algebraMap ℤ ℂ r
    push_cast
    rfl

/-- 整性可以沿 `E ↪ ℂ` 反向传递。 -/
theorem isIntegral_int_of_coe {E : IntermediateField ℚ ℂ} {x : E}
    (h : IsIntegral ℤ ((x : ℂ))) : IsIntegral ℤ x := by
  have h' : IsIntegral ℤ ((intVal E) x) := h
  exact (isIntegral_algHom_iff (intVal E) (fun _ _ hab => Subtype.ext hab)).mp h'

end SixExponentials
end FormalDerivativeSchanuel
