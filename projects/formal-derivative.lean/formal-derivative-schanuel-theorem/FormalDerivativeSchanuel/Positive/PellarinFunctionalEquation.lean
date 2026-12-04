import FormalDerivativeSchanuel.Positive.PellarinConvergence
import FormalDerivativeSchanuel.Positive.CarlitzInterpolationDiff
import FormalDerivativeSchanuel.Positive.CarlitzLogBeta
import FormalDerivativeSchanuel.Positive.KubotaLinearInstance

/-!
# 无穷 Pellarin 插值的函数方程

有限插值满足
`(t-θ) α(S_{N+1}) = (t-θ) α(β) + S_N`。
若项级数可和且 `α` 连续，对有限部分和取极限便得到
`(t-θ) α(ℒ_β) = (t-θ) α(β) + ℒ_β`，等价于
`a ℒ_β = α(ℒ_β) - α(β)`，其中 `a=(t-θ)⁻¹`。

这里只要求 `α(θ^q)=θ`、`α(β^q)=β`、`α(t)=t`，不要求整个域满足
`∀ x, α(x^q)=x`。后者与固定超越变量 `t` 不相容。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinDiff

open Filter
open FormalDerivativeSchanuel.Kubota

variable {U : Type*} [Field U] [TopologicalSpace U] [IsTopologicalRing U] [T2Space U]
variable (q : ℕ) (α : U ≃+* U) (θ t β : U)

/-- 有限部分和就是前 `N+1` 项的标准范围和。 -/
theorem partialSum_eq_sum_range (N : ℕ) :
    partialSum q θ t β N = ∑ i ∈ Finset.range (N + 1), term q θ t β i := by
  induction N with
  | zero => simp [partialSum, term_zero]
  | succ N ih =>
      rw [partialSum_succ, ih]
      exact (Finset.sum_range_succ _ (N + 1)).symm

/-- 可和时，有限部分和收敛到完整 `tsum`。 -/
theorem tendsto_partialSum_tsum (hsum : Summable (term q θ t β)) :
    Tendsto (partialSum q θ t β) atTop (nhds (∑' i, term q θ t β i)) := by
  have hrange := hsum.hasSum.tendsto_sum_nat
  have hshift := hrange.comp (tendsto_add_atTop_nat 1)
  convert hshift using 1
  funext N
  exact partialSum_eq_sum_range q θ t β N

/-- **无穷插值的乘法形式函数方程**。 -/
theorem mul_sub_alpha_tsum_of_roots
    (hθroot : α (θ ^ q) = θ) (hβroot : α (β ^ q) = β) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0)
    (hcont : Continuous α) (hsum : Summable (term q θ t β)) :
    (t - θ) * α (∑' i, term q θ t β i)
      = (t - θ) * α β + ∑' i, term q θ t β i := by
  have hS := tendsto_partialSum_tsum q θ t β hsum
  have hαS : Tendsto (fun N => α (partialSum q θ t β N)) atTop
      (nhds (α (∑' i, term q θ t β i))) :=
    (hcont.tendsto _).comp hS
  have hleft : Tendsto
      (fun N => (t - θ) * α (partialSum q θ t β (N + 1))) atTop
      (nhds ((t - θ) * α (∑' i, term q θ t β i))) :=
    (hαS.comp (tendsto_add_atTop_nat 1)).const_mul (t - θ)
  have hright : Tendsto
      (fun N => (t - θ) * α β + partialSum q θ t β N) atTop
      (nhds ((t - θ) * α β + ∑' i, term q θ t β i)) :=
    tendsto_const_nhds.add hS
  have heq (N : ℕ) :
      (t - θ) * α (partialSum q θ t β (N + 1))
        = (t - θ) * α β + partialSum q θ t β N :=
    mul_sub_alpha_partialSum_succ_of_roots q α θ t β
      hθroot hβroot hαt hpole htθ N
  exact tendsto_nhds_unique (hleft.congr heq) hright

/-- 全局 q 次根旧接口下的乘法形式函数方程。 -/
theorem mul_sub_alpha_tsum
    (hroot : ∀ x : U, α (x ^ q) = x) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0)
    (hcont : Continuous α) (hsum : Summable (term q θ t β)) :
    (t - θ) * α (∑' i, term q θ t β i)
      = (t - θ) * α β + ∑' i, term q θ t β i :=
  mul_sub_alpha_tsum_of_roots q α θ t β
    (hroot θ) (hroot β) hαt hpole htθ hcont hsum

/-- 用 `tsum` 表示的无穷插值函数方程。 -/
theorem alpha_tsum_eq_alphaβ_add_weight_mul
    (hθroot : α (θ ^ q) = θ) (hβroot : α (β ^ q) = β) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0)
    (hcont : Continuous α) (hsum : Summable (term q θ t β)) :
    α (∑' i, term q θ t β i)
      = α β + (t - θ)⁻¹ * ∑' i, term q θ t β i := by
  have h := mul_sub_alpha_tsum_of_roots q α θ t β
    hθroot hβroot hαt hpole htθ hcont hsum
  apply mul_left_cancel₀ htθ
  rw [h]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ htθ, one_mul]

/-- **Kubota 权重形式**：`a ℒ_β = α(ℒ_β) - α(β)`。 -/
theorem weight_mul_tsum_eq_alpha_sub
    (hθroot : α (θ ^ q) = θ) (hβroot : α (β ^ q) = β) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0)
    (hcont : Continuous α) (hsum : Summable (term q θ t β)) :
    (t - θ)⁻¹ * (∑' i, term q θ t β i)
      = α (∑' i, term q θ t β i) - α β := by
  have h := alpha_tsum_eq_alphaβ_add_weight_mul q α θ t β
    hθroot hβroot hαt hpole htθ hcont hsum
  calc
    (t - θ)⁻¹ * (∑' i, term q θ t β i)
        = (α β + (t - θ)⁻¹ * (∑' i, term q θ t β i)) - α β := by ring
    _ = α (∑' i, term q θ t β i) - α β := by rw [← h]

/-- 固定系数线性组合仍满足同一 Kubota 仿射方程。 -/
theorem weight_mul_sum_eq_alpha_sum_add
    {ι : Type*} [Fintype ι]
    (β d : ι → U) (hθroot : α (θ ^ q) = θ)
    (hβroot : ∀ i, α ((β i) ^ q) = β i)
    (hd : ∀ i, α (d i) = d i) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0)
    (hcont : Continuous α) (hsum : ∀ i, Summable (term q θ t (β i))) :
    (t - θ)⁻¹ * (∑ i, d i * ∑' k, term q θ t (β i) k)
      = α (∑ i, d i * ∑' k, term q θ t (β i) k)
        + ∑ i, d i * (-α (β i)) := by
  have hi (i : ι) :
      (t - θ)⁻¹ * (∑' k, term q θ t (β i) k)
        = α (∑' k, term q θ t (β i) k) - α (β i) :=
    weight_mul_tsum_eq_alpha_sub q α θ t (β i)
      hθroot (hβroot i) hαt hpole htθ hcont (hsum i)
  rw [Finset.mul_sum]
  calc
    ∑ i, (t - θ)⁻¹ * (d i * ∑' k, term q θ t (β i) k)
        = ∑ i, d i * ((t - θ)⁻¹ * (∑' k, term q θ t (β i) k)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, d i * (α (∑' k, term q θ t (β i) k) - α (β i)) :=
      Finset.sum_congr rfl fun i _ => by rw [hi i]
    _ = ∑ i, (α (d i * ∑' k, term q θ t (β i) k) + d i * (-α (β i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, hd i]
      ring
    _ = (∑ i, α (d i * ∑' k, term q θ t (β i) k))
        + ∑ i, d i * (-α (β i)) := Finset.sum_add_distrib
    _ = α (∑ i, d i * ∑' k, term q θ t (β i) k)
        + ∑ i, d i * (-α (β i)) := by rw [map_sum]

/-- 对实际 Pellarin 辅助函数向量调用线性 Kubota 归一化。 -/
theorem exists_normalized_linear_relation_of_pellarin
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β d : ι → U) (hθroot : α (θ ^ q) = θ)
    (hβroot : ∀ i, α ((β i) ^ q) = β i)
    (hd : ∀ i, α (d i) = d i) (hαt : α t = t)
    (hpole : ∀ j : ℕ, θ ^ (q ^ (j + 1)) ≠ t) (htθ : t - θ ≠ 0)
    (hcont : Continuous α) (hsum : ∀ i, Summable (term q θ t (β i)))
    (j : ι) (hj : d j ≠ 0) :
    ∃ (d' : ι → U) (u' : U),
      d' j = 1 ∧ (∀ i, α (d' i) = d' i) ∧
      (t - θ)⁻¹ * u' = α u' + ∑ i, d' i * (-α (β i)) := by
  have ha : (t - θ)⁻¹ ≠ 0 := inv_ne_zero htθ
  exact fixed_relation_of_linear_difference α (t - θ)⁻¹
    (∑ i, d i * ∑' k, term q θ t (β i) k) ha
    (fun i => -α (β i)) d hd
    (weight_mul_sum_eq_alpha_sum_add q α θ t β d hθroot hβroot hd hαt
      hpole htθ hcont hsum) j hj

end PellarinDiff

namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

open FormalDerivativeSchanuel.Positive.PellarinDiff
open scoped Topology

/-- `frobK` 把 `θ^{q^j}` 送到 `θ^{q^{j+1}}`。 -/
theorem frobK_thetaG_pow_card (j : ℕ) :
    frobK F ((thetaG F) ^ (Fintype.card F ^ j))
      = (thetaG F) ^ (Fintype.card F ^ (j + 1)) := by
  rw [map_pow, frobK_thetaG F, ← pow_mul]
  congr 1
  rw [pow_succ]
  ring

end OmegaGen
end Positive
end FormalDerivativeSchanuel
