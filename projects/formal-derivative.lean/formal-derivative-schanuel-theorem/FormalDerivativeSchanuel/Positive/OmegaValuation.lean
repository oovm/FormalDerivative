import FormalDerivativeSchanuel.Positive.OmegaValues

/-!
# 部分乘积的赋值不变量（25 号 · 第 2 步·度量层，q = 2）

`ω_N = ∏_{i=1}^{N} (1 − θ·u^{2^i})` 的每一个因子都有赋值 `1`：

`v(1 − θ·u^m) = max(v 1, v(θ·u^m)) = max(1, exp(−(m−1))) = 1`（`m ≥ 2`），

因为 `v(θ·u^m) = v(u^{m−1}) = exp(−(m−1)) < 1` 与 `v(1) = 1` 不同，
可用 `Valuation.map_add_of_distinct_val` 取等。

于是 `v(ω_N) = 1` 对所有 `N` 成立 —— 这是 Ω(θ) 极限非零的度量不变量：
Cauchy 极限若存在，其赋值必为 `1 ≠ 0`。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries LaurentSeries

/-- `v(u^k) = exp(−k)`。 -/
theorem v_uInf_pow' (k : ℕ) : Valued.v (uInf ^ k : KInf) = WithZero.exp (-(k : ℤ)) := by
  rw [uInf_pow, LaurentSeries.valuation_single_zpow]

/-- `v(u^k) < 1`（`k ≥ 1`）。 -/
theorem v_uInf_pow_lt_one (k : ℕ) (hk : 1 ≤ k) : Valued.v (uInf ^ k : KInf) < 1 := by
  rw [v_uInf_pow', WithZero.exp_lt_one_iff]
  omega

/-- 每个 Ω 因子的赋值为 `1`（`m ≥ 2`）。 -/
theorem v_one_sub_theta_mul_uInf_pow (m : ℕ) (hm : 2 ≤ m) :
    Valued.v (1 - thetaInf * uInf ^ m : KInf) = 1 := by
  rw [thetaInf_mul_uInf_pow m (by omega)]
  have hlt : Valued.v (uInf ^ (m - 1) : KInf) < 1 := v_uInf_pow_lt_one (m - 1) (by omega)
  have hne : Valued.v (1 : KInf) ≠ Valued.v (-(uInf ^ (m - 1)) : KInf) := by
    rw [Valuation.map_one, Valuation.map_neg]
    exact ne_of_gt hlt
  rw [sub_eq_add_neg]
  have hsum := Valuation.map_add_of_distinct_val
    (v := (Valued.v : Valuation KInf (WithZero (Multiplicative ℤ)))) hne
  rw [hsum, Valuation.map_one, Valuation.map_neg, max_eq_left (le_of_lt hlt)]

/-- **赋值不变量**：`v(ω_N) = 1` 对所有 `N`。 -/
theorem v_omegaPart (N : ℕ) : Valued.v (omegaPart N) = 1 := by
  induction N with
  | zero => simp [omegaPart]
  | succ N ih =>
      have hfac : Valued.v (1 - thetaInf * uInf ^ (2 ^ (N + 1)) : KInf) = 1 := by
        apply v_one_sub_theta_mul_uInf_pow
        have h : 1 < 2 ^ (N + 1) := Nat.one_lt_pow (by omega) (by norm_num)
        omega
      rw [omegaPart, Finset.prod_range_succ, ← omegaPart, Valuation.map_mul, hfac, ih, mul_one]

/-- 推论：`ω_N ≠ 0`（赋值有限 ⟹ 非零）。 -/
theorem omegaPart_ne_zero' (N : ℕ) : omegaPart N ≠ 0 := by
  intro h
  have hv := v_omegaPart N
  rw [h, map_zero] at hv
  exact zero_ne_one hv

end Omega
end Positive
end FormalDerivativeSchanuel
