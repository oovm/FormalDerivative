import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import FormalDerivativeElementary.ArithmeticFunction.LogDerivative
import FormalDerivative.ArithmeticFunction.Mangoldt

/-!
# 双权重 Selberg 恒等式

对两个完全加性权 `ℓ₁, ℓ₂`，有形式卷积恒等式

`μ * (ℓ₁ · ℓ₂) = ∂_{ℓ₂} Λ_{ℓ₁} + Λ_{ℓ₁} * Λ_{ℓ₂}`，

其中 `·` 是逐点乘法，`*` 是 Dirichlet 卷积，`∂_{ℓ₂}` 是逐点乘以 `ℓ₂` 的卷积导子。

证明只用三件事：`Λ_{ℓ} * ζ = ℓ`、卷积 Leibniz 律，以及 `ζ * μ = 1`。
本文件不涉及解析收敛或均值估计。
-/

namespace FormalDerivative

/-- 双权重 Selberg 恒等式。 -/
theorem selberg_identity {R : Type*} [CommRing R]
    (ℓ₁ ℓ₂ : ℕ → R)
    (h10 : ℓ₁ 0 = 0) (h11 : ℓ₁ 1 = 0)
    (h1mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ₁ (a * b) = ℓ₁ a + ℓ₁ b)
    (h20 : ℓ₂ 0 = 0) (h21 : ℓ₂ 1 = 0)
    (h2mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → ℓ₂ (a * b) = ℓ₂ a + ℓ₂ b) :
    ofLog (fun n => ℓ₁ n * ℓ₂ n) (by simp [h10]) *
        (ArithmeticFunction.moebius : ArithmeticFunction R) =
      convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) +
        generalizedMangoldt ℓ₁ * generalizedMangoldt ℓ₂ := by
  have hpoint : convolutionDerivation ℓ₂ (ofLog ℓ₁ h10) =
      ofLog (fun n => ℓ₁ n * ℓ₂ n) (by simp [h10]) := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [convolutionDerivation]
    · simp [convolutionDerivation, ofLog_apply, mul_comm]
  have hzeta1 : ofLog ℓ₁ h10 =
      generalizedMangoldt ℓ₁ * (ArithmeticFunction.zeta : ArithmeticFunction R) := by
    ext n
    exact (mangoldt_convolution_zeta ℓ₁ h10 h11 h1mul n).symm
  have hzeta2 : ofLog ℓ₂ h20 =
      generalizedMangoldt ℓ₂ * (ArithmeticFunction.zeta : ArithmeticFunction R) := by
    ext n
    exact (mangoldt_convolution_zeta ℓ₂ h20 h21 h2mul n).symm
  have hderiv : convolutionDerivation ℓ₂ (ofLog ℓ₁ h10) =
      convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) *
          (ArithmeticFunction.zeta : ArithmeticFunction R) +
        generalizedMangoldt ℓ₁ * ofLog ℓ₂ h20 := by
    rw [hzeta1, convolutionDerivation_mul ℓ₂ h2mul,
      convolutionDerivation_zeta_eq_ofLog ℓ₂ h20]
  have hfinal : convolutionDerivation ℓ₂ (ofLog ℓ₁ h10) =
      (convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) +
        generalizedMangoldt ℓ₁ * generalizedMangoldt ℓ₂) *
        (ArithmeticFunction.zeta : ArithmeticFunction R) := by
    rw [hderiv, hzeta2, ← mul_assoc, add_mul]
  calc
    ofLog (fun n => ℓ₁ n * ℓ₂ n) (by simp [h10]) *
        (ArithmeticFunction.moebius : ArithmeticFunction R) =
      convolutionDerivation ℓ₂ (ofLog ℓ₁ h10) *
        (ArithmeticFunction.moebius : ArithmeticFunction R) := by
        rw [hpoint]
    _ = ((convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) +
          generalizedMangoldt ℓ₁ * generalizedMangoldt ℓ₂) *
          (ArithmeticFunction.zeta : ArithmeticFunction R)) *
          (ArithmeticFunction.moebius : ArithmeticFunction R) := by
        rw [hfinal]
    _ = (convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) +
          generalizedMangoldt ℓ₁ * generalizedMangoldt ℓ₂) *
          ((ArithmeticFunction.zeta : ArithmeticFunction R) *
            (ArithmeticFunction.moebius : ArithmeticFunction R)) := by
        rw [mul_assoc]
    _ = (convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) +
          generalizedMangoldt ℓ₁ * generalizedMangoldt ℓ₂) * 1 := by
        rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
    _ = convolutionDerivation ℓ₂ (generalizedMangoldt ℓ₁) +
          generalizedMangoldt ℓ₁ * generalizedMangoldt ℓ₂ :=
        mul_one _

end FormalDerivative
