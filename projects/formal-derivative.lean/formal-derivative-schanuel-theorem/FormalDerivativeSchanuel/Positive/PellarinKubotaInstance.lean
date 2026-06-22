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

open FormalDerivativeSchanuel.Positive.CarlitzCoeffTwist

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

/-- 系数代数闭包上的函数域 `U(t)`。 -/
abbrev ClosedFunctionField := RatFunc (CoeffAlgebraicClosure F)

/-- `θ` 在 `U` 中的像。 -/
noncomputable def thetaClosed : CoeffAlgebraicClosure F :=
  algebraMap (ThetaField F) (CoeffAlgebraicClosure F) (theta F)

/-- `U(t)` 中的 Pellarin 权重。 -/
noncomputable def closedWeight : ClosedFunctionField F :=
  (RatFunc.X - RatFunc.C (thetaClosed F))⁻¹

theorem closedWeight_ne_zero : closedWeight F ≠ 0 := by
  apply inv_ne_zero
  intro h
  have hdeg : intDegree (RatFunc.X - RatFunc.C (thetaClosed F) : ClosedFunctionField F) = 1 :=
    intDegree_X_sub_C (thetaClosed F)
  rw [h, intDegree_zero] at hdeg
  norm_num at hdeg

theorem intDegree_closedWeight : intDegree (closedWeight F) = -1 :=
  intDegree_inv_X_sub_C (thetaClosed F)

/-- 取根自同构下，Pellarin 权重的正幂无非零特征向量。 -/
theorem no_eigen_closedWeight_positive_power
    (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {n : ℕ} (hn : n ≠ 0) {x : ClosedFunctionField F}
    (hx : ratFuncRootEquiv F p f x = closedWeight F ^ n * x) : x = 0 := by
  exact no_eigen_positive_power_of_intDegree
    (K := CoeffAlgebraicClosure F)
    (σ := ratFuncRootEquiv F p f)
    (hσ := ratFuncRootEquiv_intDegree F p f)
    (a := closedWeight F)
    (closedWeight_ne_zero F)
    (by rw [intDegree_closedWeight]; norm_num) hn hx

/-- Pellarin 权重乘积 `Q_n` 的 `t`-次数为 `-n`。 -/
theorem intDegree_closedIterWeightProd (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (n : ℕ) :
    intDegree (Kubota.iterWeightProd (ratFuncRootEquiv F p f) (closedWeight F) n)
      = -(n : ℤ) := by
  rw [Kubota.intDegree_iterWeightProd (ratFuncRootEquiv F p f)
    (ratFuncRootEquiv_intDegree F p f) (closedWeight_ne_zero F) n,
    intDegree_closedWeight]
  ring

/-- 迭代余项中权重逆 `Q_n⁻¹` 的 `t`-次数为 `n`。 -/
theorem intDegree_closedIterWeightProd_inv (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (n : ℕ) :
    intDegree (Kubota.iterWeightProd (ratFuncRootEquiv F p f) (closedWeight F) n)⁻¹
      = (n : ℤ) := by
  rw [Kubota.intDegree_iterWeightProd_inv (ratFuncRootEquiv F p f)
    (ratFuncRootEquiv_intDegree F p f) (closedWeight_ne_zero F) n,
    intDegree_closedWeight]
  ring

end PellarinKubotaInstance
end Positive
end FormalDerivativeSchanuel
