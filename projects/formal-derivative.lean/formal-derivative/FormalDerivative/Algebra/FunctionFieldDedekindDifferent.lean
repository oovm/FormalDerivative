import FormalDerivative.Algebra.FunctionFieldDifferentTrace
import FormalDerivative.Algebra.FunctionFieldMonogenicLocal
import Mathlib.RingTheory.Trace.Basic

/-!
# Dedekind 不同：极小多项式导数值的（迹）包含

设 `A = F[X]`、`B = ringOfIntegers F K`（`A` 在 `K` 中的整闭包）、
`K_A = F⟮X⟯`。对 `θ : B` 记 `f = minpoly A θ`、`f'(θ) = aeval θ f' ∈ B`。

本文件给出两条**真实**结论，并说明为什么不能去掉单原素（生成性）假设：

1. `minpoly_derivative_mem_traceDual`：`f'(θ) ∈ 1ᵛ = 𝔇⁻¹`（迹对偶）。
   证明只用三件事：`B` 的元素在 `A` 上整、整元素的迹整
   （`Algebra.isIntegral_trace`）、以及 `A = F[X]` 在其分式域 `K_A` 中整闭
   （`IsIntegrallyClosed.isIntegral_iff`）。其分式理想形式是
   `minpoly_derivative_mem_differentIdeal_inv`。
2. `minpoly_derivative_mem_differentIdeal_of_adjoin`：在单原素假设
   `B = A[θ]` 且 `K = K_A(θ)` 下，`f'(θ) ∈ 𝔇`。这由 `conductor = ⊤` 时的
   单原素不同公式 `𝔇 = (f'(θ))`
   （`differentIdeal_eq_span_minpoly_deriv`）直接得到，与
   `FunctionFieldKaehlerMonogenic.kaehler_annihilates_of_monogenic` 相容。

## 警告：无条件版本是假的

**不要**把 (1) 加强成「对任意 `θ : B` 都有 `f'(θ) ∈ 𝔇`」——该陈述为假。
反例：取特征不为 `2` 的域 `F`，令 `K = F(Y)` 且 `X = Y²`，于是
`A = F[X] = F[Y²]`、`B = F[Y]`，且

`𝔇 = (2Y) = (Y)`（`minpoly F[Y²] Y = T² − X`，导数值为 `2Y`，`2` 是单位）。

取常数 `θ = 2 ∈ B`：`minpoly A θ = T − 2`，`f'(θ) = 1`，但 `1 ∉ (Y) = 𝔇`。
因此迹积分性只推出 `f'(θ) ∈ 𝔇⁻¹`；`f'(θ) ∈ 𝔇` 需要生成性假设。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## 迹对偶包含（无条件成立） -/

/-- **极小多项式导数值落在迹对偶中**：对任意 `θ : O_K`，
`f'(θ) = aeval θ (minpoly F[X] θ)'` 与 `O_K` 的迹积都在 `F[X]` 中，
即 `f'(θ) ∈ 1ᵛ = 𝔇⁻¹`。

证明：`f'(θ) ∈ O_K`，故对 `b : O_K` 有 `f'(θ) · b ∈ O_K`，在 `F[X]` 上整；
整元素的迹整（`Algebra.isIntegral_trace`），而 `F[X]` 在其分式域中整闭，
故该迹属于 `(algebraMap F[X] F⟮X⟯).range`。 -/
theorem minpoly_derivative_mem_traceDual (θ : ringOfIntegers F K) :
    (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) ∈
      Submodule.traceDual F[X] F⟮X⟯ (1 : Submodule (ringOfIntegers F K) K) := by
  classical
  rw [Submodule.mem_traceDual]
  intro a ha
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
  rw [Algebra.traceForm_apply]
  -- `f'(θ)` 与 `b` 都是 `O_K` 的元素，乘积在 `O_K` 中，故在 `F[X]` 上整
  have hy : IsIntegral F[X]
      ((Polynomial.aeval θ (minpoly F[X] θ).derivative : ringOfIntegers F K) : K) :=
    (IsIntegralClosure.isIntegral_iff (R := F[X]) (A := ringOfIntegers F K)).mpr
      ⟨_, rfl⟩
  have hb : IsIntegral F[X] (algebraMap (ringOfIntegers F K) K b) :=
    (IsIntegralClosure.isIntegral_iff (R := F[X]) (A := ringOfIntegers F K)).mpr
      ⟨b, rfl⟩
  have hprod : IsIntegral F[X]
      (((Polynomial.aeval θ (minpoly F[X] θ).derivative : ringOfIntegers F K) : K) *
        algebraMap (ringOfIntegers F K) K b) :=
    hy.mul hb
  -- 整元素的迹整
  have htrace : IsIntegral F[X]
      (Algebra.trace F⟮X⟯ K
        (((Polynomial.aeval θ (minpoly F[X] θ).derivative : ringOfIntegers F K) : K) *
          algebraMap (ringOfIntegers F K) K b)) :=
    Algebra.isIntegral_trace hprod
  -- `F[X]` 在其分式域 `F⟮X⟯` 中整闭
  exact (IsIntegrallyClosed.isIntegral_iff (R := F[X]) (K := F⟮X⟯)).mp htrace

/-- **导数值落在不同理想的逆中（分式理想形式）**：
`f'(θ) ∈ (𝔇 : FractionalIdeal O_K⁰ K)⁻¹`。
由 `minpoly_derivative_mem_traceDual` 与 `dual 1 = 𝔇⁻¹` 得到。 -/
theorem minpoly_derivative_mem_differentIdeal_inv (θ : ringOfIntegers F K) :
    (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) ∈
      ((differentIdeal F[X] (ringOfIntegers F K) :
        FractionalIdeal (ringOfIntegers F K)⁰ K))⁻¹ := by
  have hsub : (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) ∈
      (FractionalIdeal.dual F[X] F⟮X⟯
        (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :
          Submodule (ringOfIntegers F K) K) := by
    rw [FractionalIdeal.coeToSubmodule_dual_one]
    exact minpoly_derivative_mem_traceDual F K θ
  have hdual : (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) ∈
      FractionalIdeal.dual F[X] F⟮X⟯
        (1 : FractionalIdeal (ringOfIntegers F K)⁰ K) :=
    FractionalIdeal.mem_coeToSubmodule.mp hsub
  rwa [dual_one_eq_differentIdeal_inv] at hdual

/-! ## 单原素情形的不同包含 -/

/-- **单原素情形的不同包含**：若 `θ` 同时生成 `O_K`（作为 `F[X]`-代数）与 `K`
（作为 `F⟮X⟯`-代数），则 `f'(θ) ∈ 𝔇`。

此时 `𝔇 = (f'(θ))`（`differentIdeal_eq_span_minpoly_deriv`），故结论直接。 -/
theorem minpoly_derivative_mem_differentIdeal_of_adjoin (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤) :
    Polynomial.aeval θ (minpoly F[X] θ).derivative ∈
      differentIdeal F[X] (ringOfIntegers F K) := by
  rw [differentIdeal_eq_span_minpoly_deriv F K θ hmon hmono]
  exact Ideal.mem_span_singleton_self _

/-! ## 跨环求值 -/

/-- 极小多项式导数值的跨环求值：`aeval (θ : K) f' = (aeval θ f' : K)`。 -/
theorem minpoly_derivative_integers_cast (θ : ringOfIntegers F K) :
    Polynomial.aeval (θ : K) (minpoly F[X] θ).derivative =
      (Polynomial.aeval θ (minpoly F[X] θ).derivative : K) :=
  aeval_integers_cast F K θ _

end

end FormalDerivative
