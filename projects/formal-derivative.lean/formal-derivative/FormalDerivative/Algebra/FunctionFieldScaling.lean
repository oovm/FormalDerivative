import FormalDerivative.Algebra.FunctionFieldRadical

/-!
# 除子极值与离散度对公共伸缩的不变性

Mason–Stothers 的陈述在把 `(a, b, c)` 同时乘以同一个非零元素 `D`（清分母）时不变：

* 每个位置的三个阶同时平移 `ord_P D`，故逐点最小值平移 `ord_P D`，次数不变
  （公共除子的次数为零，乘积公式）；
* 逐点最大值与最小值同时平移，故离散度 `max − min` 完全不变，`#S` 也不变。

因此有理函数域的 abc 归结为“清分母后”的多项式三元组。本文件把这些不变性
在除子层实现，作为 `minOrderDegree` 与 `spreadSupportDegree` 的接口。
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

/-! ## 逐点平移不变性 -/

/-- 逐点最小对公共平移的协变：`min (u+x) (min (v+x) (w+x)) = min u (min v w) + x`。 -/
theorem min_three_add_right (u v w x : ℤ) :
    min (u + x) (min (v + x) (w + x)) = min u (min v w) + x := by
  simp only [min_def]
  split_ifs <;> linarith

/-- 逐点最大对公共平移的协变。 -/
theorem max_three_add_right (u v w x : ℤ) :
    max (u + x) (max (v + x) (w + x)) = max u (max v w) + x := by
  simp only [max_def]
  split_ifs <;> linarith

/-- 逐点最小除子对公共平移的协变。 -/
theorem divisorMin_add_right (D E G H : Place F K →₀ ℤ) :
    divisorMin F K (D + H) (E + H) (G + H) = divisorMin F K D E G + H := by
  ext P
  simp only [divisorMin_apply, Finsupp.add_apply]
  exact min_three_add_right (D P) (E P) (G P) (H P)

/-- 离散度对公共平移不变。 -/
theorem divisorSpread_add_right (D E G H : Place F K →₀ ℤ) :
    divisorSpread F K (D + H) (E + H) (G + H) = divisorSpread F K D E G := by
  ext P
  simp only [divisorSpread_apply, Finsupp.add_apply, max_three_add_right]
  have h := min_three_add_right (D P) (E P) (G P) (H P)
  rw [h]
  ring

/-! ## 三个主除子在公共伸缩下的不变性 -/

/-- 同时乘以公共因子不改变最小次数。 -/
theorem minOrderDegree_mul_right {a b c D : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hD : D ≠ 0) :
    minOrderDegree F K (a * D) (b * D) (c * D) = minOrderDegree F K a b c := by
  have hzero : fullDivisorDegree F K (trueDivisorFinsupp F K D) = 0 :=
    trueDivisorDegree_eq_zero F K hD
  simp only [minOrderDegree, trueDivisorFinsupp_mul F K ha hD,
    trueDivisorFinsupp_mul F K hb hD, trueDivisorFinsupp_mul F K hc hD,
    divisorMin_add_right, fullDivisorDegree_add, hzero, add_zero]

/-- 同时乘以公共因子不改变离散度的支撑次数 `#S`。 -/
theorem spreadSupportDegree_mul_right {a b c D : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hD : D ≠ 0) :
    spreadSupportDegree F K (a * D) (b * D) (c * D) = spreadSupportDegree F K a b c := by
  rw [spreadSupportDegree, spreadSupportDegree]
  rw [trueDivisorFinsupp_mul F K ha hD, trueDivisorFinsupp_mul F K hb hD,
    trueDivisorFinsupp_mul F K hc hD, divisorSpread_add_right]

end

end FormalDerivative
