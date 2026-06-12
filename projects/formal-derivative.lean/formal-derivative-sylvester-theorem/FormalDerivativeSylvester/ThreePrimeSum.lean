import FormalDerivativeSylvester.TwoPrimeEquations

/-!
# 三个素因子的除数和乘积公式

把 `Q^b R^c` 视为第二个因子的整体，复用两素因子的规范表参数化。
本文件只提供四因子消元所需的求和接口，不声称完成四因子排除。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

variable {P Q R : F2Poly}

/-- 三个互异首一不可约因子的规范表。 -/
theorem normalizedFactors_three_pow
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic) (a b c : ℕ) :
    normalizedFactors (P ^ a * Q ^ b * R ^ c) =
      replicate a P + replicate b Q + replicate c R := by
  rw [normalizedFactors_mul (mul_ne_zero (pow_ne_zero a hP.ne_zero)
    (pow_ne_zero b hQ.ne_zero)) (pow_ne_zero c hR.ne_zero),
    normalizedFactors_two_pow hP hPM hQ hQM,
    normalizedFactors_pow, normalizedFactors_irreducible hR,
    hRM.normalize_eq_self, Multiset.nsmul_singleton]

end

end FormalDerivativeSylvester
