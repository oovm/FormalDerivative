import FormalDerivative.Algebra.FunctionFieldTwoChartTransition
import FormalDerivative.Algebra.FunctionFieldTwoChartEulerIndex

/-!
# 标准无穷多项式格的 Euler 特征

`C=F[Y]·b₀` 满足 `B₀₁=B₀+C`，故其 `H¹` 为零；
`B₀∩C` 是常数对角格，维数为 `card ι`。于是 `χ(C)=card ι`。
-/

namespace FormalDerivative

open Module Submodule
open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι F[X] (ringOfIntegers F K))

/-- `C` 的 `H0` 就是已证明的常数对角交格。 -/
theorem twoChart_h0_C_eq :
    TwoChartEulerReplacement.h0 F K (twoChartCF F K ι b) =
      twoChartB0InfCF F K ι b := rfl

/-- `C` 的 `H1` 为零，因为 `B0+C=B01`。 -/
instance twoChart_H1_C_subsingleton :
    Subsingleton (TwoChartEulerReplacement.H1 F K (twoChartCF F K ι b)) := by
  unfold TwoChartEulerReplacement.H1 TwoChartEulerReplacement.h1Den
  have htop : (TwoChartEulerReplacement.B F K ⊔ twoChartCF F K ι b).submoduleOf
      (TwoChartEulerReplacement.A F K) = ⊤ := by
    rw [← twoChartB01_eq_B0_sup_CF F K ι b]
    exact Submodule.submoduleOf_self (N := (TwoChartEulerReplacement.A F K))
  rw [htop]
  exact Submodule.Quotient.subsingleton_iff.mpr rfl

theorem twoChart_H1_C_finrank :
    finrank F (TwoChartEulerReplacement.H1 F K (twoChartCF F K ι b)) = 0 :=
  Module.finrank_eq_zero_of_subsingleton (R := F) _

/-- `χ(C)=card ι`。 -/
theorem twoChart_chi_C :
    TwoChartEulerReplacement.chi F K (twoChartCF F K ι b) = Fintype.card ι := by
  unfold TwoChartEulerReplacement.chi
  rw [twoChart_h0_C_eq, finrank_twoChartB0_inf_CF, twoChart_H1_C_finrank]
  simp

#print axioms twoChart_chi_C

end

end FormalDerivative
