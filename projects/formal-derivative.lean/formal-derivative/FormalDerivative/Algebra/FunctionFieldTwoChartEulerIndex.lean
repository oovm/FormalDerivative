import FormalDerivative.Algebra.FunctionFieldTwoChartEulerReplacement

/-!
# 两图 Euler 特征的格替换指数公式

在 `E ≤ D ≤ B01` 且 `D/E`、`H0(D)`、`H0(E)`、`H1(E)` 有限维时，
`χ(D) - χ(E) = finrank F (D/E)`。所有秩—零化都在有限商上进行，
不要求 `D`、`B0` 或 `B01` 本身是有限维 `F`-向量空间。
-/

namespace FormalDerivative

open Module Submodule
open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

namespace TwoChartEulerReplacement

/-- **格替换的 Euler 指数公式**：缩小无穷图表格 `D` 到 `E` 后，
Euler 特征的减少量恰为 `D/E` 的 `F`-维数。 -/
theorem chi_sub_chi_eq_finrank_quotient
    {D E : Submodule F K} (hED : E ≤ D) (hDA : D ≤ A F K)
    [FiniteDimensional F (h0 F K D)] [FiniteDimensional F (h0 F K E)]
    [FiniteDimensional F (H1 F K E)]
    [FiniteDimensional F (D ⧸ eSub F K D E)] :
    chi F K D - chi F K E = (finrank F (D ⧸ eSub F K D E) : ℤ) := by
  have h0img := finrank_h0Image_add_h0E F K hED
  have hqimg := finrank_h1Image_add_h0Image F K hED hDA
  have hH1 := finrank_h1D_add_h1Image F K hED
  have h0imgz : (finrank F ((h0InD F K D).map (eSub F K D E).mkQ) : ℤ) +
      (finrank F (h0 F K E) : ℤ) = finrank F (h0 F K D) := by
    exact_mod_cast h0img
  have hqimgz : (finrank F (h1Image F K D E) : ℤ) +
      (finrank F ((h0InD F K D).map (eSub F K D E).mkQ) : ℤ) =
        (finrank F (D ⧸ eSub F K D E) : ℤ) := by
    exact_mod_cast hqimg
  have hH1z : (finrank F (H1 F K D) : ℤ) +
      (finrank F (h1Image F K D E) : ℤ) = finrank F (H1 F K E) := by
    exact_mod_cast hH1
  unfold chi
  linarith

#print axioms chi_sub_chi_eq_finrank_quotient

end TwoChartEulerReplacement

end

end FormalDerivative
