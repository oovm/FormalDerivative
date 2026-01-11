import FormalDerivativeSchanuel.Positive.CarlitzBinaryIndependent

/-!
# Papanikolas Carlitz 对数判据接口与二元代数独立（25 号 · 第 3 步·二元实例，q = 2）

本块把 **Papanikolas Carlitz 对数判据**作为外部数学输入登记为具名命题
（与 `ABPLifting` 的处理方式一致，非公理）：若 `z₁,…,z_n ∈ k∞` 的指数值
`e_C(z_i)` 都在 `k = F₂(θ)` 中，且 `z_i` 在 `k` 上线性无关，则 `z_i` 在 `k` 上代数独立。

一般形式（指数值只在 `k̄` 中）需要 `k̄`/`C∞` 的形式化；这里取 `α_i ∈ k` 的
可用特例——这正是二元实例 `α₁ = 1/θ`、`α₂ = 1/(θ+1)` 所需。

用上一块的 `carlitzBinary_linearIndependent_adjoin` 验证二元实例满足判据前提，
从而（条件于判据）`λ₁ = log_C(1/θ)`、`λ₂ = log_C(1/(θ+1))` 在 `k` 上代数独立。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

/-- 基域 `k = F₂(θ)`，作为 `k∞` 的中间域。 -/
noncomputable abbrev KAdjoin : IntermediateField (ZMod 2) KInf :=
  IntermediateField.adjoin (ZMod 2) ({thetaInf} : Set KInf)

/-- **Papanikolas Carlitz 对数判据**（外部数学输入，`α_i ∈ k` 特例）：

若 `z₁,…,z_n ∈ k∞` 的指数值 `e_C(z_i)` 全在 `k = F₂(θ)` 中，且 `z_i` 在 `k` 上
线性无关，则 `z_i` 在 `k` 上代数独立。

这是 Papanikolas 关于 Carlitz 对数代数独立性定理在指数值属于 `k` 时的特例，
登记为具名命题（非公理）。 -/
def CarlitzLogCriterion : Prop :=
  ∀ (n : ℕ) (z : Fin n → KInf),
    (∀ i, expCarlitzEval (z i) ∈ KAdjoin) →
    LinearIndependent KAdjoin z →
    AlgebraicIndependent KAdjoin z

/-! ## 二元实例满足判据前提 -/

/-- 二元实例的指数值属于 `k`：`e_C(λ₁) = 1/θ`、`e_C(λ₂) = 1/(θ+1)`。 -/
theorem carlitzBinary_exp_mem_adjoin (i : Fin 2) :
    expCarlitzEval (![logTheta₁, logTheta₂] i) ∈ KAdjoin := by
  fin_cases i
  · simpa [expCarlitzEval_logTheta₁] using uInf_mem_adjoin
  · simpa [expCarlitzEval_logTheta₂, wInf_eq] using uInf_div_one_add_mem_adjoin

/-- **二元实例在 `k` 上线性无关**（由清分母版本转写）。 -/
theorem carlitzBinary_linearIndependent_KAdjoin :
    LinearIndependent KAdjoin ![logTheta₁, logTheta₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : (g 0 : KInf) * logTheta₁ + (g 1 : KInf) * logTheta₂ = 0 := by
    simpa [Fin.sum_univ_two, IntermediateField.smul_def, smul_eq_mul] using hg
  obtain ⟨h0, h1⟩ := carlitzBinary_linearIndependent_adjoin (g 0 : KInf) (g 1 : KInf)
    (g 0).2 (g 1).2 hg'
  intro i
  fin_cases i
  · exact Subtype.ext h0
  · exact Subtype.ext h1

/-- **二元实例在 `k` 上代数独立**（条件于 Papanikolas Carlitz 对数判据）。 -/
theorem carlitzBinary_algebraicIndependent_of_criterion
    (h : CarlitzLogCriterion) :
    AlgebraicIndependent KAdjoin ![logTheta₁, logTheta₂] :=
  h 2 ![logTheta₁, logTheta₂] carlitzBinary_exp_mem_adjoin
    carlitzBinary_linearIndependent_KAdjoin

end Omega
end Positive
end FormalDerivativeSchanuel
