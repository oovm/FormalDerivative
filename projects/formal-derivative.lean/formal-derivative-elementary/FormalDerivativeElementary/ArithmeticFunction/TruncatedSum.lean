import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Ring

import FormalDerivativeElementary.ArithmeticFunction.LogDerivative
import FormalDerivative.ArithmeticFunction.Mangoldt

/-!
# 有限截断的 Mangoldt 除数和

把 `Λ_ℓ * ζ = ℓ` 在 `n ≤ N` 上求和并按 Dirichlet 卷积换序，得到

`∑_{n ≤ N} ℓ(n) = ∑_{d ≤ N} Λ_ℓ(d) · (N / d)`。

右端的 `N / d` 是整数除法截断，正是有限和换序产生的边界项。再利用 `Λ_ℓ`
只在素数幂处非零，可把求和限制到素数幂。本层不涉及解析估计。
-/

namespace FormalDerivative

open ArithmeticFunction

/-- 有限截断的 Mangoldt 除数和恒等式。 -/
theorem sum_Ioc_ofLog_eq_sum_mangoldt_mul_div {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ0 : ℓ 0 = 0) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ofLog ℓ hℓ0 n =
      ∑ d ∈ Finset.Ioc 0 N, generalizedMangoldt ℓ d * ((N / d : ℕ) : R) := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (generalizedMangoldt ℓ) N]
  apply Finset.sum_congr rfl
  intro n _
  rw [ofLog_apply, ← mangoldt_convolution_zeta ℓ hℓ0 hℓ1 hℓmul n]

/-- 截断和只需遍历素数幂。 -/
theorem sum_Ioc_ofLog_eq_sum_mangoldt_filter_mul_div {R : Type*} [CommSemiring R]
    (ℓ : ℕ → R) (hℓ0 : ℓ 0 = 0) (hℓ1 : ℓ 1 = 0)
    (hℓmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ (a * b) = ℓ a + ℓ b) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, ofLog ℓ hℓ0 n =
      ∑ d ∈ (Finset.Ioc 0 N).filter IsPrimePow,
        generalizedMangoldt ℓ d * ((N / d : ℕ) : R) := by
  rw [sum_Ioc_ofLog_eq_sum_mangoldt_mul_div ℓ hℓ0 hℓ1 hℓmul N, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : IsPrimePow d
  · simp [h]
  · simp [h, generalizedMangoldt_eq_zero_of_not_isPrimePow ℓ h]

end FormalDerivative
