import FormalDerivative.Algebra.FunctionFieldInfinityKaehlerTrace
import Mathlib.RingTheory.Trace.Basic

/-!
# 倒数图的 Dedekind 不同：极小多项式导数值的（迹）包含

把 `FunctionFieldDedekindDifferent.lean`（有限图 `F[X]`）的迹积分性结论镜像到
倒数图 `F[Y]`（`Y = X⁻¹`）。设 `A = F[Y]`、`B = InfinityIntegers F K`
（`A` 在 `K` 中的整闭包）、`K_A = F(Y)`。对 `θ : B` 记
`f = minpoly A θ`、`f'(θ) = aeval θ f' ∈ B`。

与有限图完全平行，本文件给出两条**真实**结论：

1. `infinity_minpoly_derivative_mem_traceDual`：`f'(θ) ∈ 1ᵛ = (𝔇_∞)⁻¹`（迹对偶）。
   证明只用三件事：`B` 的元素在 `A` 上整、整元素的迹整
   （`Algebra.isIntegral_trace`）、以及 `A = F[Y]` 在其分式域 `K_A = F(Y)` 中整闭
   （`IsIntegrallyClosed.isIntegral_iff`）。
2. `infinity_minpoly_derivative_mem_infinityDifferentIdeal_inv`：其分式理想形式，
   由 `infinity_dual_one_eq_differentIdeal_inv`（`dual 1 = 𝔇_∞⁻¹`）得到。

## 与有限图的差异

倒数图的隐性代数实例与 `infinityChart_tower` 用的实例不再完全统一（见
`FunctionFieldInfinityKaehlerTrace.lean` 的说明）。因此 `Submodule.traceDual` 与
`FractionalIdeal.dual` 的实例参数按该文件的做法显式钉住，避免合成出与
`infinityChart_tower` 不一致的标量塔。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
-- 倒数图的隐性代数实例与 `infinityChart_tower` 只在默认透明度下 defeq，
-- 放宽重写时的透明度检查，使 `Submodule.mem_traceDual` 等能匹配钉住的实例。
set_option backward.isDefEq.respectTransparency false

/-! ## 迹对偶包含（无条件成立） -/

/-- **极小多项式导数值落在迹对偶中（倒数图）**：对任意 `θ : O_{K,∞}`，
`f'(θ) = aeval θ (minpoly F[Y] θ)'` 与 `O_{K,∞}` 的迹积都在 `F[Y]` 中，
即 `f'(θ) ∈ 1ᵛ = (𝔇_∞)⁻¹`。

证明：`f'(θ) ∈ O_{K,∞}`，故对 `b : O_{K,∞}` 有 `f'(θ) · b ∈ O_{K,∞}`，在 `F[Y]` 上整；
整元素的迹整（`Algebra.isIntegral_trace`），而 `F[Y]` 在其分式域 `F(Y)` 中整闭，
故该迹属于 `(algebraMap F[Y] F(Y)).range`。 -/
theorem infinity_minpoly_derivative_mem_traceDual (θ : InfinityIntegers F K) :
    (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) ∈
      (@Submodule.traceDual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        (1 : Submodule (InfinityIntegers F K) K)) := by
  classical
  rw [Submodule.mem_traceDual]
  intro a ha
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
  rw [Algebra.traceForm_apply]
  -- `f'(θ)` 与 `b` 都是 `O_{K,∞}` 的元素，乘积在 `O_{K,∞}` 中，故在 `F[Y]` 上整
  have hy : IsIntegral ↥(infinityPolynomials F K)
      ((Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative :
        InfinityIntegers F K) : K) :=
    (IsIntegralClosure.isIntegral_iff (R := ↥(infinityPolynomials F K))
      (A := InfinityIntegers F K)).mpr ⟨_, rfl⟩
  have hb : IsIntegral ↥(infinityPolynomials F K)
      (algebraMap (InfinityIntegers F K) K b) :=
    (IsIntegralClosure.isIntegral_iff (R := ↥(infinityPolynomials F K))
      (A := InfinityIntegers F K)).mpr ⟨b, rfl⟩
  have hprod : IsIntegral ↥(infinityPolynomials F K)
      (((Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative :
          InfinityIntegers F K) : K) *
        algebraMap (InfinityIntegers F K) K b) :=
    hy.mul hb
  -- 整元素的迹整
  have htrace : IsIntegral ↥(infinityPolynomials F K)
      (Algebra.trace ↥(infinityChartField F K) K
        (((Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative :
            InfinityIntegers F K) : K) *
          algebraMap (InfinityIntegers F K) K b)) :=
    Algebra.isIntegral_trace hprod
  -- `F[Y]` 在其分式域 `F(Y)` 中整闭
  exact (IsIntegrallyClosed.isIntegral_iff (R := ↥(infinityPolynomials F K))
    (K := ↥(infinityChartField F K))).mp htrace

/-- **导数值落在无穷远不同理想的逆中（分式理想形式）**：
`f'(θ) ∈ (𝔇_∞ : FractionalIdeal O_{K,∞}⁰ K)⁻¹`。
由 `infinity_minpoly_derivative_mem_traceDual` 与 `dual 1 = 𝔇_∞⁻¹` 得到。 -/
theorem infinity_minpoly_derivative_mem_infinityDifferentIdeal_inv
    (θ : InfinityIntegers F K) :
    (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) ∈
      ((differentIdeal ↥(infinityPolynomials F K) (InfinityIntegers F K) :
        FractionalIdeal (InfinityIntegers F K)⁰ K))⁻¹ := by
  have hsub : (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) ∈
      (@FractionalIdeal.dual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (1 : FractionalIdeal (InfinityIntegers F K)⁰ K) :
          Submodule (InfinityIntegers F K) K) := by
    rw [FractionalIdeal.coeToSubmodule_dual_one]
    exact infinity_minpoly_derivative_mem_traceDual F K θ
  have hdual : (Polynomial.aeval θ (minpoly ↥(infinityPolynomials F K) θ).derivative : K) ∈
      (@FractionalIdeal.dual ↥(infinityPolynomials F K) ↥(infinityChartField F K) K
        (InfinityIntegers F K)
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (infinityChart_tower F K) inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (1 : FractionalIdeal (InfinityIntegers F K)⁰ K)) :=
    FractionalIdeal.mem_coeToSubmodule.mp hsub
  rwa [infinity_dual_one_eq_differentIdeal_inv F K] at hdual

end

end FormalDerivative
