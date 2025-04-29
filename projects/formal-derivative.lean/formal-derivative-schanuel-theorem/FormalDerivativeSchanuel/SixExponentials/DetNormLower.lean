import FormalDerivativeSchanuel.SixExponentials.NormConjBound
import FormalDerivativeSchanuel.SixExponentials.DetNormBound

/-!
# 六指数定理：代数整数矩阵的行列式范数下界

第十个逻辑块：把行列式元素上界与共轭范数下界组合。

设 \(E\) 为数域，\(\iota:E\to\mathbb C\) 为固定嵌入，\(\gamma\) 是 \(n\times n\)
代数整数矩阵，\(\Delta=\det\gamma\ne0\)。若所有其他共轭的元素满足
\(\|\sigma(\gamma_{ij})\|\le B\)，则

\[
1\le \|\iota(\Delta)\|\,
\bigl(N!\,B^N\bigr)^{[E:\mathbb Q]-1},
\qquad N=\#n.
\]
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

open Matrix

/-- 代数整数矩阵行列式的范数下界。 -/
theorem det_norm_lower_bound
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (γ : n → n → E)
    (hint : ∀ i j, IsIntegral ℤ (γ i j))
    (hΔ : (Matrix.of γ).det ≠ 0)
    {B : ℝ}
    (hB : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j, ‖σ (γ i j)‖ ≤ B) :
    (1 : ℝ) ≤ ‖ι (Matrix.of γ).det‖ *
      (Nat.factorial (Fintype.card n) * B ^ Fintype.card n) ^
        (Module.finrank ℚ E - 1) := by
  classical
  have hIntΔ : IsIntegral ℤ (Matrix.of γ).det :=
    IsIntegral.det (M := Matrix.of γ) (fun i j => hint i j)
  have hconj : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι →
      ‖σ (Matrix.of γ).det‖ ≤
        Nat.factorial (Fintype.card n) * B ^ Fintype.card n := by
    intro σ hσ
    rw [AlgHom.map_det]
    refine norm_det_le (Matrix.map (Matrix.of γ) σ) ?_
    intro i j
    exact hB σ hσ i j
  exact norm_conj_bound ι (Matrix.of γ).det hΔ hIntΔ hconj

end SixExponentials
end FormalDerivativeSchanuel
