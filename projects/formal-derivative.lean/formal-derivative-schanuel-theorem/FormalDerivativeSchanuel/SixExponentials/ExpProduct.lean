import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic

/-!
# 六指数定理：指数乘积恒等式

第二十一个逻辑块：对 `x : Fin 2 → ℝ`、`y : Fin 3 → ℝ`、非负整数向量
`m : Fin 2 → ℕ`、`n : Fin 3 → ℕ`，有

`exp((∑ m_i x_i)(∑ n_j y_j)) = ∏_{i,j} exp(x_i y_j)^{m_i n_j}`。

这是把矩阵元 `exp(λ_m t_n)` 写成六个 `α_{ij} = exp(x_i y_j)`
的幂乘积的代数基础，供整数清分母与代数整数论证使用。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 指数乘积恒等式。 -/
theorem exp_freq_mul_node (x : Fin 2 → ℝ) (y : Fin 3 → ℝ)
    (m : Fin 2 → ℕ) (n : Fin 3 → ℕ) :
    Real.exp ((∑ i : Fin 2, (m i : ℝ) * x i) * (∑ j : Fin 3, (n j : ℝ) * y j)) =
      ∏ i : Fin 2, ∏ j : Fin 3, Real.exp (x i * y j) ^ (m i * n j) := by
  have hsum : (∑ i : Fin 2, (m i : ℝ) * x i) * (∑ j : Fin 3, (n j : ℝ) * y j) =
      ∑ i : Fin 2, ∑ j : Fin 3, ((m i * n j : ℕ) : ℝ) * (x i * y j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Real.exp_nat_mul]
end SixExponentials
end FormalDerivativeSchanuel
