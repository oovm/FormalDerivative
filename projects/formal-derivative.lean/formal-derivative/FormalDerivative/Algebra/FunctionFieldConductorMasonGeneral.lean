import FormalDerivative.Algebra.FunctionFieldConductorLocalBound
import FormalDerivative.Algebra.FunctionFieldMasonConductor

/-!
# 去有限图单原素的导子化 Mason 装配

本文件把 conductor 校正的有限位置局部界装进 `mason_of_local_bounds_neg`，
得到对任意有限可分 `K/F(X)` 成立的有限图去单原素版本：

`−(deg(𝔇 + 2·div(c) + E∞)) ≤ minDeg + #S`，

其中 `c ∈ conductor F[X] θ` 非零，`E∞` 是无穷远图的显式输入。
下一步只需把 `E∞` 用倒数图的 conductor 校正局部界关闭。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

namespace Conductorized

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

noncomputable section

set_option maxHeartbeats 2000000

/-- **去有限图单原素的导子化 Mason**：`E = 𝔇 + 2·div(c) + E∞`。 -/
theorem mason_conductorized_general
    {θ cond : ringOfIntegers F K}
    (hcond0 : cond ≠ 0) (hcond : cond ∈ conductor F[X] θ)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (D : K → K) (hD : IsDerivation D)
    (hDmap : ∀ x : F[X], D (algebraMap F[X] K x) = algebraMap F[X] K x.derivative)
    {a b c W : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a + b = c)
    (hW : W = c * D a - a * D c) (hW0 : W ≠ 0)
    (Einfty : InfinityPlace F K →₀ ℤ)
    (hinf : ∀ Q : InfinityPlace F K,
      Einfty Q + trueDivisorFinsupp F K W (Sum.inr Q) ≥
        localBoundDivisor F K a b c (Sum.inr Q)) :
    -(fullDivisorDegree F K (enlargedDifferentDivisor F K θ cond hcond0 +
        Einfty.embDomain Function.Embedding.inr)) ≤
      minOrderDegree F K a b c + spreadSupportDegree F K a b c := by
  classical
  refine mason_of_local_bounds_neg F K ha hb hc hab hW0
    (enlargedDifferentDivisor F K θ cond hcond0 +
      Einfty.embDomain Function.Embedding.inr) ?_
  intro P
  rcases P with Q | Q
  · rw [Finsupp.add_apply,
      Finsupp.embDomain_of_notMem_range Function.Embedding.inr Einfty (Sum.inl Q)
        (by rintro ⟨y, hy⟩; cases hy),
      add_zero, enlargedDifferentDivisor_inl]
    exact finitePlace_localBound_conductor F K hcond0 hcond hmon hmono D hD hDmap
      ha hb hc hab hW hW0 Q
  · have h1 : enlargedDifferentDivisor F K θ cond hcond0 (Sum.inr Q) = 0 :=
      enlargedDifferentDivisor_inr F K θ cond hcond0 Q
    have h2 :
        (Einfty.embDomain (Function.Embedding.inr (α := FinitePlace F K))) (Sum.inr Q) =
          Einfty Q :=
      Finsupp.embDomain_apply_self (Function.Embedding.inr (α := FinitePlace F K)) Einfty Q
    rw [Finsupp.add_apply, h1, h2, zero_add]
    exact hinf Q

end

end Conductorized

end FormalDerivative
