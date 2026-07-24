import FormalDerivativeRiemann.FunctionFieldZetaEulerGeneral
import FormalDerivativeElementary.FunctionField.RiemannRochFinite

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 固定次数的有效除子有限类型

Euler 乘积的第 `n` 个系数应是次数为 `n` 的有效除子数。为避免两图中零真实权重
的无穷远副本导致无限多个候选，位置按次数 `d ≤ n` 显式索引：

`AllowedPlace F K n = Σ d : Fin(n+1), places_d ⊕ infinityZeroPlaces_d`。

每个位置带正次数 `d`，其系数取 `Fin(n+1)`。若总次数为 `n`，任何系数都不会超过
`n`，所以这是有效除子的完整有限编码。本文件只建立有限类型与次数记账，
不涉及理想类、主除子商或 ζ 有理性。
-/

namespace FormalDerivativeRiemann
namespace GeneralFunctionField

open FunctionField FormalDerivative
open scoped BigOperators Polynomial RatFunc

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 次数至多 `n` 的允许位置索引。 -/
def AllowedPlace (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K] (n : ℕ) : Type _ :=
  Σ d : Fin (n + 1),
    ↥(placesOfDegree F K d.val) ⊕ ↥(infinityZeroPlacesOfDegree F K d.val)

noncomputable instance fintypeAllowedPlace {F K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K]
    [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
    [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
    [Algebra F K] [IsScalarTower F F⟮X⟯ K] (n : ℕ) : Fintype (AllowedPlace F K n) := by
  classical
  unfold AllowedPlace
  infer_instance

/-- 允许位置的几何次数。 -/
noncomputable def AllowedPlace.degree {n : ℕ} (P : AllowedPlace F K n) : ℕ :=
  P.1.val

theorem AllowedPlace.degree_pos {n : ℕ} (P : AllowedPlace F K n) :
    0 < P.degree := by
  rcases P with ⟨d, Q | Q⟩
  · have hQ := Q.property
    rw [Set.mem_setOf_eq] at hQ
    change 0 < d.val
    rw [← hQ]
    exact FormalDerivative.placeDegree_pos F K Q
  · have hQ := Q.property.2
    change 0 < d.val
    rw [← hQ]
    exact infinityDegree_pos_of_overZero F K Q Q.property.1

/-- 固定总次数上界内的有效除子：每个位置的重数至多 `n`。 -/
def BoundedEffectiveDivisor (n : ℕ) := AllowedPlace F K n → Fin (n + 1)

noncomputable instance fintypeBoundedEffectiveDivisor (n : ℕ) :
    Fintype (BoundedEffectiveDivisor F K n) := by
  classical
  unfold BoundedEffectiveDivisor
  infer_instance

/-- 有效除子的次数 `Σ a_P deg P`。 -/
noncomputable def boundedDivisorDegree {n : ℕ}
    (D : BoundedEffectiveDivisor F K n) : ℕ :=
  ∑ P, (D P).val * P.degree

/-- 次数恰为 `n` 的有效除子。 -/
def EffectiveDivisorsOfDegree (n : ℕ) :=
  {D : BoundedEffectiveDivisor F K n // boundedDivisorDegree F K D = n}

noncomputable instance fintypeEffectiveDivisorsOfDegree (n : ℕ) :
    Fintype (EffectiveDivisorsOfDegree F K n) := by
  classical
  unfold EffectiveDivisorsOfDegree
  infer_instance

/-- 零除子的次数为零。 -/
theorem boundedDivisorDegree_zero (n : ℕ) :
    boundedDivisorDegree F K (fun _ : AllowedPlace F K n => (0 : Fin (n + 1))) = 0 := by
  simp [boundedDivisorDegree]

end GeneralFunctionField
end FormalDerivativeRiemann
