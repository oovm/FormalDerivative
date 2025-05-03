import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# 六指数定理：Vandermonde 乘积上界

第十一个逻辑块：若 \(N\) 个实节点满足 \(|t_i|\le T\)，则

\[
\left|\prod_{i<j}(t_j-t_i)\right|\le (2T)^{N(N-1)/2}.
\]

这是第 3.3 步 Newton 差商上界中的 Vandermonde 因子估计。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- \(\sum_{i\in\mathrm{Fin}\,N}\#\{j>i\}=N(N-1)/2\)。 -/
theorem sum_card_Ioi_fin (N : ℕ) :
    (∑ i : Fin N, (Finset.Ioi i).card) = N * (N - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i)]
  rw [Finset.sum_range_reflect (fun i => i) N]
  simp [Finset.sum_range_id]

/-- Vandermonde 乘积的绝对值上界。 -/
theorem abs_prod_Ioi_sub_le {N : ℕ} (t : Fin N → ℝ) {T : ℝ}
    (_hT : 0 ≤ T) (ht : ∀ i, |t i| ≤ T) :
    |∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (t j - t i)| ≤
      (2 * T) ^ (N * (N - 1) / 2) := by
  classical
  simp only [Finset.abs_prod]
  have hfactor : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i, |t j - t i| ≤ 2 * T := by
    intro i j _
    calc
      |t j - t i| ≤ |t j| + |t i| := abs_sub _ _
      _ ≤ T + T := add_le_add (ht j) (ht i)
      _ = 2 * T := by ring
  have hprod_le : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |t j - t i|) ≤
      ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (2 * T) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact Finset.prod_nonneg (fun j _ => abs_nonneg _)
    · exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
        (fun j hj => hfactor i j hj)
  have hconst : (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (2 * T)) =
      (2 * T) ^ (N * (N - 1) / 2) := by
    simp only [Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
  exact hprod_le.trans_eq hconst

end SixExponentials
end FormalDerivativeSchanuel
