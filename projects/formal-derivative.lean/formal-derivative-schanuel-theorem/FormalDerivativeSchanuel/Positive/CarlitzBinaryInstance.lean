import FormalDerivativeSchanuel.Positive.CarlitzPeriodIdentify
import FormalDerivativeSchanuel.Positive.OmegaValuation

/-!
# 二元实例的对数点（25 号 · 第 3 步·二元实例，q = 2）

按超越性研究地图第 3 项，二元实例取

`λ₁ = log_C(1/θ) = log_C(u)`，`λ₂ = log_C(1/(θ+1)) = log_C(u/(1+u))`。

本块交付：

* 赋值：`v(u) = exp(−1)`、`v(1+u) = 1`、`v(u/(1+u)) = exp(−1)`，
  故两个对数点都在闭球 `v ≤ exp 1` 内；
* **代数指数值**：由闭球右逆，
  `e_C(λ₁) = u = 1/θ`，`e_C(λ₂) = u/(1+u) = 1/(θ+1)`。

这样 `(λ₁, λ₂)` 满足 Papanikolas Carlitz 对数定理的“指数值代数”前提；
剩余前提（`λ₁, λ₂` 在 `k = F₂(θ)` 上线性无关）是下一逻辑块的目标。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

local instance factPrimeTwoBin : Fact (Nat.Prime 2) := ⟨by decide⟩

/-! ## 赋值 -/

/-- `v(u) = exp(−1)`。 -/
theorem v_uInf_eq : Valued.v uInf = (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) := by
  simpa using v_uInf_pow' 1

/-- `1 + u ≠ 0` 且 `v(1+u) = 1`。 -/
theorem v_one_add_uInf : Valued.v (1 + uInf : KInf) = 1 := by
  have hne : Valued.v (1 : KInf) ≠ Valued.v uInf := by
    intro h
    rw [Valuation.map_one, v_uInf_eq] at h
    have h' : (0 : ℤ) = -1 := by
      apply WithZero.exp_inj.mp
      rw [WithZero.exp_zero]
      exact h
    norm_num at h'
  rw [Valuation.map_add_of_distinct_val
    (v := (Valued.v : Valuation KInf (WithZero (Multiplicative ℤ)))) hne,
    Valuation.map_one, v_uInf_eq, max_eq_left]
  exact le_of_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))

/-- `1 + u ≠ 0`。 -/
theorem one_add_uInf_ne_zero : (1 + uInf : KInf) ≠ 0 := by
  intro h
  have hv := v_one_add_uInf
  rw [h, map_zero] at hv
  exact zero_ne_one hv

/-- `v(u/(1+u)) = exp(−1)`。 -/
theorem v_uInf_div_one_add_uInf :
    Valued.v (uInf / (1 + uInf)) = (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) := by
  rw [div_eq_mul_inv, Valuation.map_mul, map_inv₀, v_uInf_eq, v_one_add_uInf]
  simp

/-- `v(u) ≤ exp 1`。 -/
theorem uInf_mem_ball : Valued.v uInf ≤ WithZero.exp 1 := by
  rw [v_uInf_eq]
  exact WithZero.exp_le_exp.mpr (by norm_num)

/-- `v(u/(1+u)) ≤ exp 1`。 -/
theorem uInf_div_one_add_mem_ball : Valued.v (uInf / (1 + uInf)) ≤ WithZero.exp 1 := by
  rw [v_uInf_div_one_add_uInf]
  exact WithZero.exp_le_exp.mpr (by norm_num)

/-! ## 对数点与代数指数值 -/

/-- `λ₁ = log_C(1/θ) = log_C(u)`。 -/
noncomputable def logTheta₁ : KInf := OmegaGen.logCarlitzEval (ZMod 2) uInf

/-- `λ₂ = log_C(1/(θ+1)) = log_C(u/(1+u))`。 -/
noncomputable def logTheta₂ : KInf :=
  OmegaGen.logCarlitzEval (ZMod 2) (uInf / (1 + uInf))

/-- **代数指数值**：`e_C(λ₁) = 1/θ = u`。 -/
theorem expCarlitzEval_logTheta₁ : expCarlitzEval logTheta₁ = uInf := by
  rw [logTheta₁, ← expCarlitzEvalG_zmod_two_eq]
  exact OmegaGen.expCarlitzEvalG_logCarlitzEval (F := ZMod 2) (p := 2) (f := 1)
    (by norm_num) (by rw [card_zmod_two]; norm_num) uInf_mem_ball

/-- **代数指数值**：`e_C(λ₂) = 1/(θ+1) = u/(1+u)`。 -/
theorem expCarlitzEval_logTheta₂ :
    expCarlitzEval logTheta₂ = uInf / (1 + uInf) := by
  rw [logTheta₂, ← expCarlitzEvalG_zmod_two_eq]
  exact OmegaGen.expCarlitzEvalG_logCarlitzEval (F := ZMod 2) (p := 2) (f := 1)
    (by norm_num) (by rw [card_zmod_two]; norm_num) uInf_div_one_add_mem_ball

/-! ## 指数值属于 `k = F₂(θ)` -/

/-- 指数值 `1/θ = u` 属于 `k = F₂(θ)`（`IntermediateField.adjoin F₂ {θ}`）。 -/
theorem uInf_mem_adjoin :
    uInf ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf) := by
  have hθ : thetaInf ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf) :=
    IntermediateField.subset_adjoin (ZMod 2) ({thetaInf} : Set KInf)
      (Set.mem_singleton thetaInf)
  have hu : uInf = thetaInf⁻¹ := by rw [thetaInf, inv_inv]
  rw [hu]
  exact IntermediateField.inv_mem (IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf)) hθ

/-- 指数值 `1/(θ+1) = u/(1+u)` 属于 `k = F₂(θ)`。 -/
theorem uInf_div_one_add_mem_adjoin :
    uInf / (1 + uInf) ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf) := by
  have hmem : uInf ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf) :=
    uInf_mem_adjoin
  have h1u : (1 + uInf) ∈ IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf) :=
    add_mem (one_mem (IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf))) hmem
  exact div_mem hmem h1u

/-- 两个对数点都在闭球内。 -/
theorem logTheta₁_mem_ball : Valued.v logTheta₁ ≤ WithZero.exp 1 := by
  rw [logTheta₁]
  have h := OmegaGen.v_logCarlitzEval_eq (F := ZMod 2) (z := uInf) (m := -1)
    uInf_ne_zero v_uInf_eq (by norm_num)
  rw [h, v_uInf_eq]
  exact WithZero.exp_le_exp.mpr (by norm_num)

theorem logTheta₂_mem_ball : Valued.v logTheta₂ ≤ WithZero.exp 1 := by
  rw [logTheta₂]
  have h := OmegaGen.v_logCarlitzEval_eq (F := ZMod 2)
    (z := uInf / (1 + uInf)) (m := -1)
    (div_ne_zero uInf_ne_zero one_add_uInf_ne_zero) v_uInf_div_one_add_uInf (by norm_num)
  rw [h, v_uInf_div_one_add_uInf]
  exact WithZero.exp_le_exp.mpr (by norm_num)

end Omega
end Positive
end FormalDerivativeSchanuel
