import FormalDerivativeFermat.Comparison.IntegerBudget
import FormalDerivativeFermat.Experiments.NumberFieldLogDefect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# 良态权重的条件性费马排除：权重预算被根式不等式取代

`no_fermat_of_weighted_size_budget` 把整数费马排除压成三个假设：一阶配平、
Wronskian 非零、尺寸预算

`rad(x^n y^n z^n) · (M(x^n) + M(y^n)) < z^n`。

`NumberFieldLogDefect.lean` 证明：若权重在每个素数上满足 `|w p| ≤ C log p`
（“良态”），则 `M(x^n) + M(y^n) ≤ C n (log x + log y)`。

本文件把两者接起来：良态权重的尺寸预算被纯根式不等式

`rad(x^n y^n z^n) · C n (log x + log y) < z^n`

蕴含。于是条件性排除中的权重预算假设完全消失，剩下的只有 radical 与高度
的比较，也就是 abc 型输入。权重仍取整数值（Wronskian 链需要整除），良态性
通过实嵌入表达。
-/

namespace FormalDerivative

open UniqueFactorizationMonoid
open scoped BigOperators

/-- 整数值权重规模与实值权重规模一致：`M_w(N)` 的强制转换。 -/
theorem realWeightedLogSize_intCast (w : ℕ → ℤ) (N : ℕ) :
    realWeightedLogSize (fun p => (w p : ℝ)) N = (weightedLogSize w N : ℝ) := by
  unfold realWeightedLogSize weightedLogSize
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcast : ((w p).natAbs : ℝ) = |(w p : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  simp only [Nat.cast_mul, hcast]

/-- **良态权重的条件性费马排除**：若权重在每个素数上满足 `|w p| ≤ C log p`，
且纯根式不等式成立，则在配平与 Wronskian 非零的前提下 `x^n + y^n = z^n` 无解。 -/
theorem no_fermat_of_tame_weight {w : ℕ → ℤ} {C : ℝ}
    (hw : ∀ p, p.Prime → |(w p : ℝ)| ≤ C * Real.log p)
    {x y z n : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcop_xy : x.Coprime y) (hcop_yz : y.Coprime z)
    (hF : x ^ n + y ^ n = z ^ n)
    (hbal : weightedArithmeticDerivative w ⟨z ^ n, pow_ne_zero n hz⟩ =
      weightedArithmeticDerivative w ⟨x ^ n, pow_ne_zero n hx⟩ +
        weightedArithmeticDerivative w ⟨y ^ n, pow_ne_zero n hy⟩)
    (hW : (x ^ n : ℤ) * weightedArithmeticDerivative w ⟨y ^ n, pow_ne_zero n hy⟩ -
        (y ^ n : ℤ) * weightedArithmeticDerivative w ⟨x ^ n, pow_ne_zero n hx⟩ ≠ 0)
    (hrad : ((radical (x ^ n * y ^ n * z ^ n) : ℕ) : ℝ) *
        (C * n * (Real.log x + Real.log y)) < (z ^ n : ℝ)) :
    False := by
  have hcost := fermat_weighted_cost_le (w := fun p => (w p : ℝ)) (C := C) hw hx hy n
  have hbudgetR : ((radical (x ^ n * y ^ n * z ^ n) : ℕ) : ℝ) *
      (realWeightedLogSize (fun p => (w p : ℝ)) (x ^ n) +
        realWeightedLogSize (fun p => (w p : ℝ)) (y ^ n)) < (z ^ n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)) hrad
  have hbudget : radical (x ^ n * y ^ n * z ^ n) *
      (weightedLogSize w (x ^ n) + weightedLogSize w (y ^ n)) < z ^ n := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    rw [← realWeightedLogSize_intCast w (x ^ n), ← realWeightedLogSize_intCast w (y ^ n)]
    exact hbudgetR
  exact no_fermat_of_weighted_size_budget w hx hy hz hcop_xy hcop_yz hF hbal hW hbudget

end FormalDerivative
