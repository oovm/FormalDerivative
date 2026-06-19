import FormalDerivative.Algebra.FunctionFieldTwoChartTransition
import FormalDerivative.Algebra.FunctionFieldLaurentIntegralClosure

/-!
# 反向整基过渡矩阵

由 `B01=B∞[1/Y]`，每个 `b0_i` 经适当 `Y^{n_i}` 乘后进入 `B∞`。
取统一 `L` 后得到反向坐标矩阵 `Q`，其第 `i` 列是 `Y^L b0_i` 在 `bInf` 下的坐标。
本文件只交付 `Q` 的构造与列公式；正向 `P Q` 的行列式恒等式另行证明。
-/

namespace FormalDerivative

open Module Submodule
open scoped Polynomial RatFunc nonZeroDivisors Matrix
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
  (b0 : Module.Basis ι F[X] (ringOfIntegers F K))
  (bInf : Module.Basis ι ↥(infinityPolynomials F K) (InfinityIntegers F K))

/-- `b0_i∈B01`，因为 `B0⊆B01`。 -/
theorem twoChart_b0_basis_mem_B01 (i : ι) : (b0 i : K) ∈ twoChartB01 F K :=
  twoChartB0_le_B01 F K (b0 i).2

/-- 每个 `b0_i` 的 `Y`-分母指数。 -/
noncomputable def twoChartReverseDenominator (i : ι) : ℕ :=
  Classical.choose ((mem_twoChartB01_iff_exists_pow_mul_mem_BInf F K).mp
    (twoChart_b0_basis_mem_B01 F K b0 i))

theorem twoChartReverseDenominator_spec (i : ι) :
    functionFieldXInv F K ^ twoChartReverseDenominator F K b0 i * (b0 i : K) ∈
      twoChartBInf F K :=
  Classical.choose_spec ((mem_twoChartB01_iff_exists_pow_mul_mem_BInf F K).mp
    (twoChart_b0_basis_mem_B01 F K b0 i))

/-- 所有反向分母的共同上界。 -/
noncomputable def twoChartReverseL : ℕ :=
  Finset.univ.sup (twoChartReverseDenominator F K b0)

theorem twoChartReverseDenominator_le_L (i : ι) :
    twoChartReverseDenominator F K b0 i ≤ twoChartReverseL F K b0 :=
  Finset.le_sup (f := twoChartReverseDenominator F K b0) (Finset.mem_univ i)

/-- 统一 `L` 后，`Y^L b0_i∈B∞`。 -/
theorem functionFieldXInv_pow_reverseL_mul_b0_mem_BInf (i : ι) :
    functionFieldXInv F K ^ twoChartReverseL F K b0 * (b0 i : K) ∈
      twoChartBInf F K := by
  let n := twoChartReverseDenominator F K b0 i
  let L := twoChartReverseL F K b0
  have hnL : n ≤ L := twoChartReverseDenominator_le_L F K b0 i
  have hsplit : L = (L - n) + n := (Nat.sub_add_cancel hnL).symm
  change functionFieldXInv F K ^ L * (b0 i : K) ∈ twoChartBInf F K
  rw [hsplit, pow_add, mul_assoc]
  exact (twoChartBInf F K).mul_mem
    (twoChartXInvPow_mem_BInf F K (L - n))
    (twoChartReverseDenominator_spec F K b0 i)

/-- `Y^L b0_i` 对应的 `B∞` 元素。 -/
noncomputable def twoChartReverseIntegral (i : ι) : InfinityIntegers F K :=
  ⟨functionFieldXInv F K ^ twoChartReverseL F K b0 * (b0 i : K),
    functionFieldXInv_pow_reverseL_mul_b0_mem_BInf F K b0 i⟩

/-- 反向过渡矩阵 `Q`：第 `i` 列是 `Y^L b0_i` 在 `bInf` 下的坐标。 -/
noncomputable def twoChartTransitionQ : Matrix ι ι ↥(infinityPolynomials F K) :=
  fun j i => bInf.repr (twoChartReverseIntegral F K b0 i) j

/-- `Q` 的列代入公式。 -/
theorem twoChartTransitionQ_column_K (i : ι) :
    ∑ j, algebraMap ↥(infinityPolynomials F K) K
        (twoChartTransitionQ F K b0 bInf j i) * (bInf j : K) =
      functionFieldXInv F K ^ twoChartReverseL F K b0 * (b0 i : K) := by
  have hrepr : twoChartReverseIntegral F K b0 i =
      ∑ j, bInf.repr (twoChartReverseIntegral F K b0 i) j • bInf j :=
    (bInf.sum_repr _).symm
  have hK := congrArg (algebraMap (InfinityIntegers F K) K) hrepr
  rw [map_sum] at hK
  change functionFieldXInv F K ^ twoChartReverseL F K b0 * (b0 i : K) =
    ∑ j, algebraMap (InfinityIntegers F K) K
      (bInf.repr (twoChartReverseIntegral F K b0 i) j • bInf j) at hK
  calc
    ∑ j, algebraMap ↥(infinityPolynomials F K) K
          (twoChartTransitionQ F K b0 bInf j i) * (bInf j : K) =
        ∑ j, algebraMap (InfinityIntegers F K) K
          (bInf.repr (twoChartReverseIntegral F K b0 i) j • bInf j) := by
      apply Finset.sum_congr rfl
      intro j hj
      change algebraMap ↥(infinityPolynomials F K) K (bInf.repr _ j) * (bInf j : K) =
        algebraMap (InfinityIntegers F K) K (bInf.repr _ j • bInf j)
      rw [Algebra.smul_def, map_mul]
      rfl
    _ = functionFieldXInv F K ^ twoChartReverseL F K b0 * (b0 i : K) := hK.symm

#print axioms functionFieldXInv_pow_reverseL_mul_b0_mem_BInf
#print axioms twoChartTransitionQ_column_K

end

end FormalDerivative
