import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# 幺半群代数上的权导子

对交换系数环 `R` 与取值为 `R` 的权重 `w`，在 `R[M]` 上按基向量线性延拓
`∂ [n] = w n • [n]`，得到幺半群代数上的线性映射。

权重必须取值于系数环：`ℓ` 的取值是加法群元素，只有落到 `R` 上才能作为标量使用。
当 `w (a * b) = w a + w b` 时，`∂` 满足 Leibniz 律。
-/

namespace FormalDerivative

/-- 幺半群代数上的线性自同态类型，用作权导子的载体。 -/
abbrev WeightedEnd (R M : Type*) [Semiring R] [Monoid M] : Type _ :=
  MonoidAlgebra R M →ₗ[R] MonoidAlgebra R M

/-- 在基向量上按权重 `w` 线性延拓的权导子：
`∂ [n] = w n • [n]`。 -/
noncomputable def weightedDerivation {R M : Type*} [Semiring R] [Monoid M]
    (w : M → R) : WeightedEnd R M where
  toFun f := Finsupp.linearCombination R (fun m => MonoidAlgebra.single m (w m)) f.coeff
  map_add' f g := by
    simp
  map_smul' r f := by
    simp

/-- 权导子在单个基向量上的取值。 -/
@[simp]
theorem weightedDerivation_single {R M : Type*} [Semiring R] [Monoid M]
    (w : M → R) (m : M) (r : R) :
    weightedDerivation w (MonoidAlgebra.single m r) =
      MonoidAlgebra.single m (r * w m) := by
  simp [weightedDerivation, Finsupp.linearCombination_single, MonoidAlgebra.smul_single]

/-- 权重在乘法上加性时，权导子满足 Leibniz 律。 -/
theorem weightedDerivation_leibniz {R M : Type*} [CommSemiring R] [Monoid M]
    (w : M → R) (hw : ∀ a b : M, w (a * b) = w a + w b)
    (f g : MonoidAlgebra R M) :
    weightedDerivation w (f * g) =
      weightedDerivation w f * g + f * weightedDerivation w g := by
  induction f using MonoidAlgebra.induction_on with
  | of a =>
      induction g using MonoidAlgebra.induction_on with
      | of b =>
          simp [MonoidAlgebra.of_apply, weightedDerivation_single, hw a b,
            MonoidAlgebra.single_mul_single, add_comm, add_left_comm, add_assoc]
      | add g₁ g₂ ih₁ ih₂ =>
          rw [mul_add, map_add, ih₁, ih₂]
          simp [mul_add, add_assoc, add_left_comm, add_comm]
      | smul r g ih =>
          rw [mul_smul_comm, map_smul, ih, map_smul, mul_smul_comm, smul_add]
          simp [mul_smul_comm, smul_add]
  | add f₁ f₂ ih₁ ih₂ =>
      simp [add_mul, map_add, ih₁, ih₂, add_comm, add_left_comm, add_assoc]
  | smul r f ih =>
      simp [smul_mul_assoc, map_smul, ih, smul_add, add_comm, add_left_comm, add_assoc]

/-- 权导子对权重加法线性：两个权重之和的导子是导子之和。 -/
theorem weightedDerivation_add {R M : Type*} [CommSemiring R] [Monoid M]
    (w₁ w₂ : M → R) :
    weightedDerivation (fun m => w₁ m + w₂ m) =
      weightedDerivation w₁ + weightedDerivation w₂ := by
  apply LinearMap.ext
  intro f
  induction f using MonoidAlgebra.induction_on with
  | of m => simp [weightedDerivation_single, add_mul]
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | smul r f ih => simp [map_smul, ih]

/-- 不同权重的导子可交换：它们在幺半群基上都是对角算子。 -/
theorem weightedDerivation_comp_commute {R M : Type*} [CommSemiring R] [Monoid M]
    (w₁ w₂ : M → R) :
    (weightedDerivation w₁).comp (weightedDerivation w₂) =
      (weightedDerivation w₂).comp (weightedDerivation w₁) := by
  apply LinearMap.ext
  intro f
  induction f using MonoidAlgebra.induction_on with
  | of m =>
      simp only [LinearMap.comp_apply, MonoidAlgebra.of_apply, weightedDerivation_single]
      congr 1
      ac_rfl
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | smul r f ih => simp [map_smul, ih]

end FormalDerivative
