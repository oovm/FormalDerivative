import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators

import FormalDerivativeSchanuel.Positive.OmegaValues

/-!
# 有限层 Ω 多项式与零点（25 号 · 第 2 步·零点层，q = 2）

Anderson–Thakur 函数的截断

`Ω_N(t) = ∏_{i=1}^{N} (1 − t·u^{2^i}) ∈ k∞[t]`

在 `t = θ^{2^i}`（`1 ≤ i ≤ N`）处取零，因为第 `i` 个因子化归
`1 − u^{2^i}·θ^{2^i} = 1 − (uθ)^{2^i} = 0`。

同时 `Ω_N(θ) = ω_N`（已有的部分乘积），把多项式层与点值层接起来。
这份文件为 blueprint 第 2 步的“无穷多个不同零点 ⇒ 函数超越”提供有限层组合核心。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Polynomial

/-- 有限层 Ω 多项式：`Ω_N(t) = ∏_{i=1}^{N} (1 − t·u^{2^i})`。 -/
noncomputable def omegaPoly (N : ℕ) : Polynomial KInf :=
  ∏ j ∈ Finset.range N, (1 - Polynomial.C (uInf ^ (2 ^ (j + 1))) * Polynomial.X)

/-- **多项式层与点值层一致**：`Ω_N(θ) = ω_N`。 -/
theorem omegaPoly_eval_theta (N : ℕ) :
    (omegaPoly N).eval thetaInf = omegaPart N := by
  rw [omegaPoly, omegaPart, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_comm]

/-- **零点**：`Ω_N(θ^{2^i}) = 0`（`1 ≤ i ≤ N`）。 -/
theorem omegaPoly_eval_pow_eq_zero (N i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (omegaPoly N).eval (thetaInf ^ (2 ^ i)) = 0 := by
  rw [omegaPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨i - 1, ?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Nat.sub_add_cancel hi1]
    have h2 : uInf ^ (2 ^ i) * thetaInf ^ (2 ^ i) = 1 := by
      rw [← mul_pow, mul_comm uInf thetaInf, thetaInf_mul_uInf, one_pow]
    rw [h2, sub_self]

end Omega
end Positive
end FormalDerivativeSchanuel
