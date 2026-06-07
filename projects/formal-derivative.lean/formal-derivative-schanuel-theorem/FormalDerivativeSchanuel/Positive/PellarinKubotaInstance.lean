import FormalDerivativeSchanuel.Positive.CarlitzCoeffTwist
import FormalDerivativeSchanuel.Positive.KubotaLinearInstance

/-!
# Pellarin 权重的 Kubota 非共振实例

在 `K = F(θ)`、`U = K(t)` 上，插值函数的公共权重为
`a = (t-θ)⁻¹`，其 `t`-次数为 `-1`。系数 Frobenius 保持该次数，故
`σ x = a^n x`（`n ≠ 0`）只有零解。这里只准备权重与线性接口；
实际辅助函数 `L_i ∈ K(t)` 或其代数扩张由后续解析层提供。
-/

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinKubotaInstance

open RatFunc
open FormalDerivativeSchanuel.Kubota
open CarlitzCoeffTwist

variable (F : Type*) [Field F]

/-- 外层函数域 `F(θ)(t)`。 -/
abbrev FunctionField := RatFunc (RatFunc F)

/-- Pellarin 的公共权重 `a = (t-θ)⁻¹`。 -/
noncomputable def weight : FunctionField F :=
  (t F - algebraMap (RatFunc F) (FunctionField F) (theta F))⁻¹

theorem t_sub_theta_ne_zero :
    t F - algebraMap (RatFunc F) (FunctionField F) (theta F) ≠ 0 := by
  intro h
  have hdeg : intDegree (t F - algebraMap (RatFunc F) (FunctionField F) (theta F)) = 1 := by
    exact intDegree_X_sub_C (theta F)
  rw [h, intDegree_zero] at hdeg
  norm_num at hdeg

theorem weight_ne_zero : weight F ≠ 0 := by
  exact inv_ne_zero (t_sub_theta_ne_zero F)

theorem intDegree_weight : intDegree (weight F) = -1 := by
  exact intDegree_inv_X_sub_C (theta F)

/-- Pellarin 权重的正幂非共振条件。 -/
theorem no_eigen_weight_positive_power (q : ℕ) [NeZero q] {n : ℕ} (hn : n ≠ 0)
    {x : FunctionField F}
    (hx : ratFuncCoeffFrob F q x = weight F ^ n * x) : x = 0 := by
  exact no_eigen_positive_power_of_intDegree (ratFuncCoeffFrob F q)
    (ratFuncCoeffFrob_intDegree F q) (weight_ne_zero F)
    (by rw [intDegree_weight]; norm_num) hn hx

end PellarinKubotaInstance
end Positive
end FormalDerivativeSchanuel
