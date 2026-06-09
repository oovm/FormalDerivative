import FormalDerivative.Algebra.FunctionFieldMasonRatFuncUnconditional
import FormalDerivative.Algebra.FunctionFieldInfinityRelNormDegree

/-!
# 无穷远不同除子的 `Y=0` 部分

`infinityEinftySharp` 只在 `(Y)` 上方的位置取
`v_Q(𝔇∞) - 2 ord_Q(Y)`。本文件把这一支撑限制显式分解为
`differentZeroPart - 2 principalZeroPart`，并证明其次数关系。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 1600000

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 位置 `Q` 是否位于 `Y=0` 上方。 -/
def infinityOverZero (Q : InfinityPlace F K) : Prop :=
  Q.asIdeal ∈ (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)

noncomputable instance infinityOverZeroDecidable (Q : InfinityPlace F K) :
    Decidable (infinityOverZero F K Q) :=
  Classical.propDecidable _

/-- `𝔇∞` 在 `Y=0` 上方的部分。 -/
noncomputable def infinityDifferentZeroPart : InfinityPlace F K →₀ ℤ :=
  (infinityDifferentExponentFinsupp F K).filter (infinityOverZero F K)

/-- `Y` 的无穷远主除子在 `Y=0` 上方的部分。 -/
noncomputable def infinityPrincipalZeroPart : InfinityPlace F K →₀ ℤ :=
  (infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K)).filter
    (infinityOverZero F K)

@[simp]
theorem infinityDifferentZeroPart_apply (Q : InfinityPlace F K) :
    infinityDifferentZeroPart F K Q =
      if infinityOverZero F K Q then (infinityDifferentExponent F K Q : ℤ) else 0 := by
  simp [infinityDifferentZeroPart, Finsupp.filter_apply]

@[simp]
theorem infinityPrincipalZeroPart_apply (Q : InfinityPlace F K) :
    infinityPrincipalZeroPart F K Q =
      if infinityOverZero F K Q
      then infinityOrder F K Q (functionFieldXInv F K) else 0 := by
  have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
  rw [infinityPrincipalZeroPart, Finsupp.filter_apply]
  by_cases hQ : infinityOverZero F K Q
  · simp [hQ, infinityPrincipalDivisor_eq_infinityOrder F K Q hY]
  · simp [hQ]

/-- `E∞ = 𝔇∞⁰ - 2 div⁰(Y)`。 -/
theorem infinityEinftySharp_eq_differentZeroPart_sub :
    infinityEinftySharp F K =
      infinityDifferentZeroPart F K - 2 • infinityPrincipalZeroPart F K := by
  classical
  ext Q
  simp only [infinityOverZero, infinityEinftySharp_apply,
    infinityDifferentZeroPart_apply, infinityPrincipalZeroPart_apply,
    Finsupp.sub_apply, Finsupp.smul_apply]
  by_cases hQ : Q.asIdeal ∈
      (Ideal.span {infinityChartX F K}).primesOver (InfinityIntegers F K)
  · simp only [hQ, ite_true]
    ring
  · simp only [hQ, ite_false]
    ring

/-- `div⁰(Y)` 的总次数为 `r=[K:F(X)]`。 -/
theorem infinityDivisorDegree_principalZeroPart :
    infinityDivisorDegree F K (infinityPrincipalZeroPart F K) =
      (Module.finrank F⟮X⟯ K : ℤ) := by
  classical
  have hY : functionFieldXInv F K ≠ 0 := inv_ne_zero (functionFieldX_ne_zero F K)
  have hEq : infinityPrincipalDivisorFinsupp F K (functionFieldXInv F K) =
      infinityPrincipalZeroPart F K := by
    ext Q
    rw [infinityPrincipalDivisorFinsupp_apply, infinityPrincipalZeroPart_apply]
    by_cases hQ : infinityOverZero F K Q
    · simp [hQ, infinityPrincipalDivisor_eq_infinityOrder F K Q hY]
    · have hzero : infinityOrder F K Q (functionFieldXInv F K) = 0 := by
        rw [← infinityCoord_eq]
        exact infinityOrder_infinityCoord_eq_zero_of_not_mem F K Q hQ
      simp [hQ, infinityPrincipalDivisor_eq_infinityOrder F K Q hY, hzero]
  have h := fullDivisorDegree_infinityPrincipalDivisorFinsupp_functionFieldXInv F K
  rw [fullDivisorDegree_embDomain_inr] at h
  rw [← hEq]
  exact h

#print axioms infinityEinftySharp_eq_differentZeroPart_sub
#print axioms infinityDivisorDegree_principalZeroPart

end

end FormalDerivative
