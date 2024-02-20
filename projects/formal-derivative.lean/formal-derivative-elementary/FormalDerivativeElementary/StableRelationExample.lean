import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Basic

import FormalDerivative

/-!
# 稳定的非平凡关系实例

在 `ℚ[x, y]` 上取权重 `w(x) = 1`、`w(y) = -1`，导子 `D` 由
`D x = x`、`D y = -y` 确定。关系式 `x * y - 1` 在 `D` 下稳定：
`D (x * y - 1) = x * y - x * y = 0`。

这给出一个非平凡的正例：关系理想在导子下稳定，商导子可以下降。
与 `CompatibilityCounterexample` 中“数值配平但不稳定”的反例相对照。
-/

namespace FormalDerivativeElementary

open FormalDerivative
open MvPolynomial

/-- 两个变量的下标类型。 -/
abbrev Var2 := Fin 2

/-- 权重 `(1, -1)`。 -/
def stableWeight : Var2 → ℚ := ![1, -1]

/-- 关系式 `x * y - 1`。 -/
noncomputable def stableRelation : MvPolynomial Var2 ℚ :=
  X 0 * X 1 - 1

/-- 由权重 `(1, -1)` 确定的导子。 -/
noncomputable def stableDerivation : Derivation ℚ (MvPolynomial Var2 ℚ) (MvPolynomial Var2 ℚ) :=
  MvPolynomial.mkDerivation ℚ fun i => C (stableWeight i) * X i

/-- 关系式在导子下取零。 -/
theorem stableDerivation_relation : stableDerivation stableRelation = 0 := by
  simp [stableDerivation, stableRelation, stableWeight, MvPolynomial.mkDerivation_X]
  ring

/-- 把 mathlib 的 `Derivation` 接入项目统一的 `IsDerivation` 接口。 -/
noncomputable def stableIsDerivation : IsDerivation stableDerivation where
  map_add a b := stableDerivation.map_add a b
  map_mul a b := by
    rw [stableDerivation.leibniz a b]
    simp only [smul_eq_mul]
    ring

/-- 关系理想 `(x * y - 1)` 在导子下稳定。 -/
theorem stableRelation_idealStable :
    IdealStable stableDerivation
      (Ideal.span ({stableRelation} : Set (MvPolynomial Var2 ℚ))) := by
  rw [idealStable_span_singleton_iff stableIsDerivation stableRelation]
  rw [stableDerivation_relation]
  exact Ideal.zero_mem _

/-- 稳定关系上的商导子存在。 -/
noncomputable def stableQuotientDerivation :
    MvPolynomial Var2 ℚ ⧸ Ideal.span ({stableRelation} : Set (MvPolynomial Var2 ℚ)) →
      MvPolynomial Var2 ℚ ⧸ Ideal.span ({stableRelation} : Set (MvPolynomial Var2 ℚ)) :=
  quotientDerivation stableDerivation (Ideal.span {stableRelation})
    stableIsDerivation stableRelation_idealStable

end FormalDerivativeElementary
