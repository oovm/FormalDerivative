import FormalDerivativeElementary.FunctionField.RiemannRochFinite
import FormalDerivativeElementary.FunctionField.RiemannInequality

/-!
# 无条件 Riemann 不等式

`FunctionFieldRiemannInequality.riemannInequality` 需要显式假设
`[FiniteDimensional F ↥(riemannRochSpace F K D)]`。T30
（`FunctionFieldRiemannRochFinite`）已证明任意除子的 `L(D)` 在 `F` 上有限维，
因此可以去掉该假设。

本文件给出无条件版本：

`dim_F L(D) ≤ (trueDeg D).toNat + 1`，

仍保留两项实质数学假设：

* `hconst : finrank F L(0) = 1`（常数域恰为 `F`）；
* `hD` / `hred`（除子逐点非负，且只在正真实权重位置取正）。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

/-- **无条件 Riemann 不等式**：`L(D)` 的有限维性由 T30 提供，不再作为假设。 -/
theorem riemannInequality_unconditional
    (hconst : Module.finrank F ↥(riemannRochSpace F K 0) = 1)
    (D : Place F K →₀ ℤ)
    (hD : ∀ P, 0 ≤ D P)
    (hred : ∀ P, truePlaceDegree F K P = 0 → D P ≤ 0) :
    Module.finrank F ↥(riemannRochSpace F K D) ≤ (trueDegreeOf F K D).toNat + 1 := by
  haveI : FiniteDimensional F ↥(riemannRochSpace F K D) :=
    finiteDimensional_riemannRochSpace F K D
  exact riemannInequality F K hconst D hD hred

end

end FormalDerivative
