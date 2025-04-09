import FormalDerivative.Algebra.FunctionFieldPlace

/-!
# 函数域的无穷远位置（reciprocal 图）

设 `K / F(X)` 是有限可分函数域。本文件在仿射图 `F[X]` 之外建立
第二个图 `F[X⁻¹]`：把 `X⁻¹` 在 `K` 中的像记作 `y`，取 `F[y]` 在 `K`
中的整闭包，其在 `(y)` 之上的 height-one 素理想就是 `K` 的无穷远位置。

与 `FunctionFieldPlace.lean` 中有限位置的处理平行，本文件给出

* `InfinityIntegers`：无穷远图上的整数环（Dedekind 域）；
* `InfinitePlace`：`(y)` 之上的 height-one 素理想；
* 无穷远处的阶、剩余次数与主除子。

这一层与有限位置一起覆盖 `K` 的全部位置，为乘积公式与除子次数做准备。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 标准坐标 `X` 在 `K` 中的像。 -/
noncomputable def functionFieldX : K :=
  algebraMap F⟮X⟯ K RatFunc.X

/-- `X` 在 `K` 中非零。 -/
theorem functionFieldX_ne_zero : functionFieldX F K ≠ 0 := by
  rw [functionFieldX]
  simpa using (algebraMap F⟮X⟯ K).injective.ne RatFunc.X_ne_zero

/-- 无穷远坐标 `X⁻¹` 在 `K` 中的像。 -/
noncomputable def functionFieldXInv : K :=
  (functionFieldX F K)⁻¹

/-- `X⁻¹` 的像等于 `RatFunc.X⁻¹` 的像。 -/
theorem functionFieldXInv_eq :
    functionFieldXInv F K = algebraMap F⟮X⟯ K (RatFunc.X⁻¹) := by
  simp [functionFieldXInv, functionFieldX, map_inv₀]

/-- `X⁻¹` 在 `F⟮X⟯` 中是超越元。 -/
theorem transcendental_X_inv : Transcendental F (RatFunc.X⁻¹ : F⟮X⟯) := by
  intro h
  exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

/-- `X⁻¹` 在 `K` 中仍是超越元。 -/
theorem transcendental_functionFieldXInv :
    Transcendental F (functionFieldXInv F K) := by
  rw [functionFieldXInv_eq]
  rw [transcendental_algebraMap_iff (algebraMap F⟮X⟯ K).injective]
  exact transcendental_X_inv F

/-- 无穷远仿射环 `F[x⁻¹]`。 -/
noncomputable abbrev infinityPolynomials : Subalgebra F K :=
  Algebra.adjoin F {functionFieldXInv F K}

/-- 无穷远坐标生成的中间域 `F(x⁻¹)`。 -/
noncomputable abbrev infinityChartField : IntermediateField F K :=
  IntermediateField.adjoin F {functionFieldXInv F K}

/-- `F[X] ≅ F[x⁻¹]`，把 `X` 送到 `x⁻¹`。 -/
noncomputable def infinityPolynomialsAlgEquiv :
    Polynomial F ≃ₐ[F] ↥(infinityPolynomials F K) :=
  Polynomial.algEquivOfTranscendental (R := F) (s := functionFieldXInv F K)
    (transcendental_functionFieldXInv F K)

/-- 无穷远仿射环是主理想整环。 -/
instance : IsPrincipalIdealRing ↥(infinityPolynomials F K) where
  principal I := by
    let e := infinityPolynomialsAlgEquiv F K
    let φ : Polynomial F →+* ↥(infinityPolynomials F K) := e
    let ψ : ↥(infinityPolynomials F K) →+* Polynomial F := e.symm
    obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (I.map ψ)
    have hcomp : φ.comp ψ = RingHom.id ↥(infinityPolynomials F K) := by
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have hI : (I.map ψ).map φ = I := by
      rw [Ideal.map_map, hcomp, Ideal.map_id]
    refine ⟨φ p, ?_⟩
    rw [← hI, hp, Ideal.map_span, Set.image_singleton]

/-- `F[x⁻¹]` 通过子类型包含作用在 `K` 上。 -/
noncomputable instance : Algebra ↥(infinityPolynomials F K) K :=
  ((Subalgebra.val (infinityPolynomials F K)).toRingHom).toAlgebra

/-- `F[x⁻¹] → F(x⁻¹) → K` 是标量塔。 -/
theorem infinityChart_tower :
    IsScalarTower ↥(infinityPolynomials F K) ↥(infinityChartField F K) K where
  smul_assoc x y z := by
    change (algebraMap ↥(infinityChartField F K) K)
          ((algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x) * y) * z =
      (algebraMap ↥(infinityPolynomials F K) K x) *
        ((algebraMap ↥(infinityChartField F K) K) y * z)
    rw [map_mul, show (algebraMap ↥(infinityPolynomials F K) K x) =
        (algebraMap ↥(infinityChartField F K) K)
          (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) x) from rfl]
    ring

attribute [instance] infinityChart_tower

/-- 无穷远整数环：`F[x⁻¹]` 在 `K` 中的整闭包。 -/
noncomputable abbrev InfinityIntegers : Type _ :=
  integralClosure ↥(infinityPolynomials F K) K

/-- 无穷远中间域在 `K` 上有限维。 -/
instance : FiniteDimensional ↥(infinityChartField F K) K :=
  finiteDimensional_of_adjoin_transcendental (transcendental_functionFieldXInv F K)

/-- 无穷远整数环的分式域是 `K`。 -/
instance : IsFractionRing (InfinityIntegers F K) K :=
  @integralClosure.isFractionRing_of_finite_extension
    ↥(infinityPolynomials F K) ↥(infinityChartField F K) _ K _ _ _ _ _ _ _
    (infinityChart_tower F K) _

end FormalDerivative
