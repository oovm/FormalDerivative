import FormalDerivativeSchanuel.SixExponentials.SixExpGammaMat
import FormalDerivativeSchanuel.SixExponentials.SixExpNormBound
import FormalDerivativeSchanuel.SixExponentials.DetNormLower

/-!
# 六指数定理：同一行列式范数下界

第二十八个逻辑块：把 `det_norm_lower_bound` 应用到清分母矩阵 `γ`，得到

`1 ≤ A^{E0·N} · |δ| · (N! · ((A·B)^{E0})^N)^{[E:ℚ]-1}`，

其中 `δ = det(exp(λ_m t_n))`。这是第 3.2 步的下界，之后取对数即可。
-/

open Matrix Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 清分母矩阵行列式的范数下界（对 `δ` 的形式）。 -/
theorem det_norm_lower_bound_gamma
    {E : Type*} [Field E] [NumberField E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) {N : ℕ} (A E0 : ℕ)
    {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} {β : Fin 2 → Fin 3 → E}
    (hβ : ∀ i j, ι (β i j) = (A : ℂ) * ((Real.exp (x i * y j) : ℝ) : ℂ))
    (hb : ∀ i j, IsIntegral ℤ (β i j))
    (mf : Fin N → Fin 2 → ℕ) (nf : Fin N → Fin 3 → ℕ)
    (hle : ∀ m n, ∑ i : Fin 2, ∑ j : Fin 3, mf m i * nf n j ≤ E0)
    (hA : 1 ≤ A) {Ba : ℝ} (hBa : 1 ≤ Ba)
    (hβnorm : ∀ σ : E →ₐ[ℚ] ℂ, σ ≠ ι → ∀ i j, ‖σ (β i j)‖ ≤ (A : ℝ) * Ba)
    (hfreq : Function.Injective (freqOf x mf))
    (hnode : StrictMono (nodeOf y nf)) :
    (1 : ℝ) ≤ (A : ℝ) ^ (E0 * N) *
      |(expFinMat (freqOf x mf) (nodeOf y nf)).det| *
      (Nat.factorial N * (((A : ℝ) * Ba) ^ E0) ^ N) ^ (Module.finrank ℚ E - 1) := by
  have hintegral : ∀ m n, IsIntegral ℤ
      ((fun m n => gammaMat A E0 β mf nf m n) m n) :=
    fun m n => isIntegral_gammaMat A E0 β hb mf nf hle m n
  have hdetne : (Matrix.of (fun m n => gammaMat A E0 β mf nf m n)).det ≠ 0 := by
    change (gammaMat A E0 β mf nf).det ≠ 0
    exact det_gammaMat_ne_zero (E := E) (ι : E →+* ℂ) A E0 hβ mf nf hle hA
      hfreq hnode
  have hmain := det_norm_lower_bound (E := E) ι
    (fun m n => gammaMat A E0 β mf nf m n) hintegral hdetne
    (B := ((A : ℝ) * Ba) ^ E0)
    (fun σ hσ m n => norm_gammaMat_le (σ : E →+* ℂ) A E0 β mf nf
      (fun i j => hβnorm σ hσ i j) hBa hA hle m n)
  have hid : ι (Matrix.of (fun m n => gammaMat A E0 β mf nf m n)).det =
      (A : ℂ) ^ (E0 * N) * ((expFinMat (freqOf x mf) (nodeOf y nf)).det : ℂ) := by
    change ι (gammaMat A E0 β mf nf).det =
      (A : ℂ) ^ (E0 * N) * ((expFinMat (freqOf x mf) (nodeOf y nf)).det : ℂ)
    exact map_det_gammaMat (E := E) (ι : E →+* ℂ) A E0 hβ mf nf hle
  rw [hid, norm_mul, norm_pow, norm_natCast, Complex.norm_real] at hmain
  simpa [mul_assoc] using hmain

end SixExponentials
end FormalDerivativeSchanuel
