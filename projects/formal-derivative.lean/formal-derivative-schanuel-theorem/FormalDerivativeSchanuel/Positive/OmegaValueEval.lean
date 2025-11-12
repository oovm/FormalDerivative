import FormalDerivativeSchanuel.Positive.OmegaZeroK
import FormalDerivativeSchanuel.Positive.OmegaLimit
import FormalDerivativeSchanuel.Positive.OmegaEval
import FormalDerivativeSchanuel.Positive.OmegaProduct
import FormalDerivativeSchanuel.Positive.CarlitzPeriod

/-!
# `Ω(θ)`：函数值等于点值极限（25 号 · 第 3 步·点值层，q = 2）

函数层 `Ω(t) = Σ_j a_j t^j` 在 `t = θ` 处的取值应与点值层的极限
`omegaAtTheta = lim_N ω_N` 一致。本块证明

`Σ_j a_j·θ^j = lim_N ω_N`（作为 `tsum` 与拓扑极限）。

证明路线：
* 部分和 `Σ_{j≤N} a_j θ^j` 与部分乘积 `ω_N = (Ω_N)(θ)` 之差为
  `Σ_{j≤N} (a_j − coeff_j Ω_N)·θ^j`，赋值 `≤ exp(N − 2^{N+1}) → 0`；
* 故 `Σ_{j≤N} a_jθ^j → lim ω_N = omegaAtTheta`；
* 另一方面系数界给出 `Σ_j a_jθ^j` 可和，其部分和趋于 `tsum`；
* 极限唯一给出 `tsum = omegaAtTheta`。

于是 `carlitzPeriod = (θ²·omegaAtTheta)⁻¹ = (θ²·Ω(θ))⁻¹`
在同一归一化下被固定。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter Polynomial
open scoped Topology WithZeroTopology

/-- **任意次幂的赋值**：`v(θ^j) = exp j`。 -/
theorem v_thetaInf_pow_any (j : ℕ) :
    Valued.v (thetaInf ^ j : KInf) = WithZero.exp (j : ℤ) := by
  rw [map_pow, v_thetaInf, ← WithZero.exp_nsmul]
  congr 1
  rw [nsmul_eq_mul, mul_one]

/-- `(Ω_N)(θ) = Σ_{j≤N} coeff_j(Ω_N)·θ^j`。 -/
theorem eval_omegaPoly_eq_sum (N : ℕ) :
    (omegaPoly N).eval thetaInf
      = ∑ j ∈ Finset.range (N + 1), (omegaPoly N).coeff j * thetaInf ^ j := by
  have hdeg : (omegaPoly N).natDegree < N + 1 := by
    have := natDegree_omegaPoly_le N
    omega
  exact Polynomial.eval_eq_sum_range' hdeg thetaInf

/-- **部分和与部分乘积之差**：`Σ_{j≤N} a_jθ^j − ω_N = Σ_{j≤N}(a_j − coeff_j Ω_N)θ^j`。 -/
theorem omegaEvalSumK_sub_omegaPart (N : ℕ) :
    omegaEvalSumK thetaInf N - omegaPart N
      = ∑ j ∈ Finset.range (N + 1),
          (omegaCoeff j - (omegaPoly N).coeff j) * thetaInf ^ j := by
  rw [omegaEvalSumK, ← omegaPoly_eval_theta, eval_omegaPoly_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **差的赋值界**：`v(Σ_{j≤N}(a_j − coeff_j Ω_N)θ^j) ≤ exp(N − 2^{N+1})`。 -/
theorem v_omegaEvalSumK_sub_omegaPart_le (N : ℕ) :
    Valued.v (omegaEvalSumK thetaInf N - omegaPart N)
      ≤ WithZero.exp ((N : ℤ) - ((2 : ℤ) ^ (N + 1))) := by
  rw [omegaEvalSumK_sub_omegaPart]
  refine v_sum_le_of_forall_int fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjN : j ≤ N := by omega
  rw [Valuation.map_mul, v_thetaInf_pow_any]
  calc Valued.v (omegaCoeff j - (omegaPoly N).coeff j) * WithZero.exp (j : ℤ)
      ≤ WithZero.exp (-(2 ^ (N + 1) : ℤ)) * WithZero.exp (j : ℤ) :=
        mul_le_mul_left (v_omegaCoeff_sub_coeff_le hjN) _
    _ = WithZero.exp (-(2 ^ (N + 1) : ℤ) + (j : ℤ)) := withZero_exp_mul _ _
    _ ≤ WithZero.exp ((N : ℤ) - ((2 : ℤ) ^ (N + 1))) := by
        rw [WithZero.exp_le_exp]
        have hcast : (j : ℤ) ≤ (N : ℤ) := by exact_mod_cast hjN
        linarith

/-- **部分和与部分乘积之差趋于零**。 -/
theorem tendsto_omegaEvalSumK_sub_omegaPart :
    Tendsto (fun N => omegaEvalSumK thetaInf N - omegaPart N) atTop (𝓝 0) := by
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_eval_bound_int 0) g hg
  filter_upwards [hlim] with N hN
  refine lt_of_le_of_lt (v_omegaEvalSumK_sub_omegaPart_le N) ?_
  simpa using hN

/-- **`Σ_j a_jθ^j` 可和**（系数界 `v(a_j) ≤ exp(2−2^{j+1})`）。 -/
theorem summable_omegaCoeff_mul_theta :
    Summable (fun j : ℕ => omegaCoeff j * thetaInf ^ j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  apply tendsto_zero_of_valuation_tendsto
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨K, hK⟩ : ∃ K : ℤ, g = WithZero.exp K :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  have hlim := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp
    (tendsto_exp_coeff_bound 2 1 0 (le_refl 1)) (WithZero.exp K)
    (fun h => WithZero.exp_ne_zero h)
  filter_upwards [hlim] with j hj
  rw [hK, Set.mem_Iio]
  refine lt_of_le_of_lt ?_ (by simpa using hj)
  rw [Valuation.map_mul, v_thetaInf_pow_any]
  calc Valued.v (omegaCoeff j) * WithZero.exp (j : ℤ)
      ≤ WithZero.exp ((2 : ℤ) - (2 : ℤ) ^ (j + 1)) * WithZero.exp (j : ℤ) :=
        mul_le_mul_left (v_omegaCoeff_le j) _
    _ = WithZero.exp (((2 : ℤ) - (2 : ℤ) ^ (j + 1)) + (j : ℤ)) := withZero_exp_mul _ _
    _ ≤ WithZero.exp ((2 : ℤ) + (j : ℤ) - (2 : ℤ) ^ j) := by
        rw [WithZero.exp_le_exp]
        have h2 : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ]; ring
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
        rw [h2]
        linarith

/-- 部分和趋于 `tsum`。 -/
theorem tendsto_omegaEvalSumK_theta :
    Tendsto (fun N => omegaEvalSumK thetaInf N) atTop
      (𝓝 (∑' j, omegaCoeff j * thetaInf ^ j)) := by
  have h := (summable_omegaCoeff_mul_theta.hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def] at h
  simpa [omegaEvalSumK] using h

/-- **函数值等于点值极限**：`Σ_j a_j·θ^j = Ω(θ) = lim_N ω_N`。 -/
theorem tsum_omegaCoeff_mul_theta :
    (∑' j, omegaCoeff j * thetaInf ^ j) = omegaAtTheta := by
  have hsum := tendsto_omegaEvalSumK_theta
  have hdiff := tendsto_omegaEvalSumK_sub_omegaPart
  have hpart := tendsto_omegaPart
  have hto : Tendsto (fun N => omegaEvalSumK thetaInf N) atTop (𝓝 omegaAtTheta) := by
    have h := hdiff.add hpart
    simpa [sub_add_cancel] using h
  exact tendsto_nhds_unique hsum hto

/-- **`Ω` 在 `θ` 处的值与归一化点值一致**：`Σ_j a_jθ^j = θ²·omegaValue`。 -/
theorem tsum_omegaCoeff_mul_theta_eq_value :
    (∑' j, omegaCoeff j * thetaInf ^ j) = thetaInf ^ 2 * omegaValue := by
  rw [tsum_omegaCoeff_mul_theta]
  exact omegaAtTheta_eq

end Omega
end Positive
end FormalDerivativeSchanuel
