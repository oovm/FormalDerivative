import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# 六指数定理：有限实指数和的导数

第二个逻辑块：定义有限实指数和

\[
f(t)=\sum_{i\in I} c_i e^{\lambda_i t},
\]

并证明其导数公式

\[
f'(t)=\sum_{i\in I} c_i\lambda_i e^{\lambda_i t}.
\]

这是后续零点计数与 Rolle 归纳的分析入口。本文件不含零点计数本身。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 有限实指数和。 -/
noncomputable def expSum {ι : Type*} [Fintype ι] (μ c : ι → ℝ) : ℝ → ℝ :=
  fun t => ∑ i, c i * Real.exp (μ i * t)

/-- 单项的导数：\((c e^{\lambda t})' = c\lambda e^{\lambda t}\)。 -/
theorem hasDerivAt_exp_mul (a c t : ℝ) :
    HasDerivAt (fun s : ℝ => c * Real.exp (a * s))
      (c * (a * Real.exp (a * t))) t := by
  have h : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h' := h.exp
  have h'' := h'.const_mul c
  convert h'' using 1
  ring

/-- 有限指数和的导数公式。 -/
theorem hasDerivAt_expSum {ι : Type*} [Fintype ι] (μ c : ι → ℝ) (t : ℝ) :
    HasDerivAt (expSum μ c)
      (∑ i, c i * (μ i * Real.exp (μ i * t))) t := by
  have h : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s : ℝ => c i * Real.exp (μ i * s))
        (c i * (μ i * Real.exp (μ i * t))) t :=
    fun i _ => hasDerivAt_exp_mul (μ i) (c i) t
  convert HasDerivAt.sum h using 1
  ext s
  simp [expSum]

end SixExponentials
end FormalDerivativeSchanuel
