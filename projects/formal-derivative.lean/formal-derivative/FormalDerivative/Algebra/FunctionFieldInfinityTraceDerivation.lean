import FormalDerivative.Algebra.FunctionFieldInfinityChart
import FormalDerivative.Algebra.FunctionFieldInfinityLocalBound
import FormalDerivative.Algebra.FunctionFieldTraceDerivation

/-!
# 倒数图的迹–导子交换（去 conductor 损失：无穷远第一块）

有限图已证 `D (Tr x) = Tr (D x)`（`FunctionFieldTraceDerivation`）。本文件对倒数图
导子 `Δ = −X²·D = d/dY`（`Y = X⁻¹`）证明同一恒等式：

`Δ (Tr_{K/F(Y)} x) = Tr_{K/F(Y)} (Δ x)`，

以及乘积形式

`Δ (Tr (z * b)) = Tr (Δ z * b) + Tr (z * Δ b)`。

其中迹取中间域 `F(Y) = infinityChartField F K`。证明路线：`Δ` 把 `F(Y)` 映入自身
（`F(Y)` 由 `Y` 与 `F` 生成，`Δ` 在有理函数上就是 `d/dY`），于是把一般迹–导子引理
`dR_trace_eq_trace_derivation` 实例化到 `R = F(Y)`。

## `Δ` 保持 `F(Y)`

`F(Y) = Frac(F[Y])`；对 `v = p/q`（`p,q ∈ F[Y]`），
`Δ v = (Δp·q − p·Δq)/q²`，而 `Δ` 在 `F[Y]` 上就是 `infinityChartDerivative`
（`reciprocalDerivation_algebraMap`），故 `Δ v ∈ F(Y)`。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

/-- `F[Y] → K` 单射。 -/
private theorem algebraMap_infinityPolynomials_injective :
    Function.Injective (algebraMap ↥(infinityPolynomials F K) K) := by
  intro a b h
  apply IsFractionRing.injective ↥(infinityPolynomials F K) ↥(infinityChartField F K)
  apply FaithfulSMul.algebraMap_injective ↥(infinityChartField F K) K
  calc algebraMap ↥(infinityChartField F K) K
        (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) a)
      = algebraMap ↥(infinityPolynomials F K) K a :=
        @IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
          ↥(infinityChartField F K) K _ _ _ _ _ _ (infinityChart_tower F K) a
    _ = algebraMap ↥(infinityPolynomials F K) K b := h
    _ = algebraMap ↥(infinityChartField F K) K
          (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) b) :=
        (@IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
          ↥(infinityChartField F K) K _ _ _ _ _ _ (infinityChart_tower F K) b).symm

/-- `F[Y]` 在 `K` 中的像落在 `F(Y)` 内。 -/
private theorem algebraMap_infinityPolynomials_mem (w : ↥(infinityPolynomials F K)) :
    algebraMap ↥(infinityPolynomials F K) K w ∈ infinityChartField F K := by
  rw [@IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
    ↥(infinityChartField F K) K _ _ _ _ _ _ (infinityChart_tower F K)]
  exact (algebraMap ↥(infinityPolynomials F K) ↥(infinityChartField F K) w).2

/-- 倒数导子保持无穷远中间域 `F(Y)`。 -/
theorem reciprocalDerivation_mem_infinityChartField
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (v : ↥(infinityChartField F K)) :
    reciprocalDerivation F K D (v : K) ∈ infinityChartField F K := by
  classical
  obtain ⟨x, y, hy, hxy⟩ :=
    IsFractionRing.div_surjective ↥(infinityPolynomials F K) v
  have hy0 : (y : ↥(infinityPolynomials F K)) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hyK : algebraMap ↥(infinityPolynomials F K) K (y : ↥(infinityPolynomials F K)) ≠ 0 :=
    fun h => hy0 (algebraMap_infinityPolynomials_injective F K h)
  by_cases hx : x = 0
  · have hv0 : v = 0 := by rw [← hxy, hx, map_zero, zero_div]
    rw [hv0]
    have hzero : reciprocalDerivation F K D (((0 : ↥(infinityChartField F K)) : K)) = 0 := by
      show -(functionFieldX F K) ^ 2 * D (((0 : ↥(infinityChartField F K)) : K)) = 0
      rw [show (((0 : ↥(infinityChartField F K)) : K)) = 0 from rfl, hD.map_zero, mul_zero]
    rw [hzero]
    exact zero_mem _
  · have hxK : algebraMap ↥(infinityPolynomials F K) K x ≠ 0 := fun h =>
      hx (algebraMap_infinityPolynomials_injective F K (by simpa using h))
    have hvK : (v : K) = algebraMap ↥(infinityPolynomials F K) K x /
        algebraMap ↥(infinityPolynomials F K) K (y : ↥(infinityPolynomials F K)) := by
      have h := congrArg (fun e : ↥(infinityChartField F K) =>
        algebraMap ↥(infinityChartField F K) K e) hxy
      rw [map_div₀] at h
      rw [← @IsScalarTower.algebraMap_apply ↥(infinityPolynomials F K)
        ↥(infinityChartField F K) K _ _ _ _ _ _ (infinityChart_tower F K)] at h
      exact h.symm
    rw [hvK,
      IsDerivation.map_div (reciprocalDerivation F K D)
        (isDerivation_reciprocalDerivation F K D hD) hxK hyK,
      reciprocalDerivation_algebraMap F K D hD hDmap x,
      reciprocalDerivation_algebraMap F K D hD hDmap (y : ↥(infinityPolynomials F K))]
    refine IntermediateField.div_mem _ ?_ ?_
    · refine IntermediateField.sub_mem _ ?_ ?_
      · exact IntermediateField.mul_mem _ (algebraMap_infinityPolynomials_mem F K _)
          (algebraMap_infinityPolynomials_mem F K _)
      · exact IntermediateField.mul_mem _ (algebraMap_infinityPolynomials_mem F K _)
          (algebraMap_infinityPolynomials_mem F K _)
    · rw [pow_two]
      exact IntermediateField.mul_mem _ (algebraMap_infinityPolynomials_mem F K _)
        (algebraMap_infinityPolynomials_mem F K _)

/-- 倒数导子在 `F(Y)` 上的限制（仍记作 `Δ`）。 -/
noncomputable def infinityChartFieldDerivative
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative) :
    ↥(infinityChartField F K) → ↥(infinityChartField F K) :=
  fun v => ⟨reciprocalDerivation F K D (v : K),
    reciprocalDerivation_mem_infinityChartField F K D hD hDmap v⟩

/-- `Δ` 与 `F(Y) → K` 的相容性（按定义）。 -/
theorem infinityChartFieldDerivative_compat
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (r : ↥(infinityChartField F K)) :
    reciprocalDerivation F K D (algebraMap ↥(infinityChartField F K) K r) =
      algebraMap ↥(infinityChartField F K) K (infinityChartFieldDerivative F K D hD hDmap r) :=
  rfl

/-- **迹–导子交换（倒数图）**：`Δ (Tr x) = Tr (Δ x)`，
迹取自 `F(Y) = infinityChartField F K`。 -/
theorem infinity_trace_derivative
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (x : K) :
    infinityChartFieldDerivative F K D hD hDmap
        (Algebra.trace ↥(infinityChartField F K) K x) =
      Algebra.trace ↥(infinityChartField F K) K (reciprocalDerivation F K D x) :=
  dR_trace_eq_trace_derivation
    (R := ↥(infinityChartField F K)) (K := K)
    (Module.finBasis ↥(infinityChartField F K) K)
    (reciprocalDerivation F K D) (infinityChartFieldDerivative F K D hD hDmap)
    (isDerivation_reciprocalDerivation F K D hD)
    (infinityChartFieldDerivative_compat F K D hD hDmap)
    (FaithfulSMul.algebraMap_injective ↥(infinityChartField F K) K) x

/-- **乘积形式（倒数图）**：`Δ (Tr (z * b)) = Tr (Δ z * b) + Tr (z * Δ b)`。 -/
theorem infinity_trace_derivative_mul
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    (z b : K) :
    infinityChartFieldDerivative F K D hD hDmap
        (Algebra.trace ↥(infinityChartField F K) K (z * b)) =
      Algebra.trace ↥(infinityChartField F K) K (reciprocalDerivation F K D z * b) +
        Algebra.trace ↥(infinityChartField F K) K (z * reciprocalDerivation F K D b) := by
  rw [infinity_trace_derivative F K D hD hDmap (z * b),
    (isDerivation_reciprocalDerivation F K D hD).map_mul, map_add]

end

end FormalDerivative
