import FormalDerivativeSchanuel.Positive.CarlitzBinaryInstanceG

/-!
# 插值分母在 `t = θ` 处的非零性

由 `θ` 在 `F` 上超越，对每个 `j ≥ 1`，多项式 `X^(q^j)-X` 非零，
故 `θ^(q^j)-θ ≠ 0`。这保证 Pellarin 插值的有限分母在目标点不消失。
-/

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

variable (F : Type*) [Field F] [Fintype F]

/-- `X^(q^j)-X` 作为多项式非零（`j ≥ 1`、`q ≥ 2`）。 -/
theorem theta_pow_sub_X_polynomial_ne_zero (j : ℕ) (hj : 1 ≤ j) :
    (Polynomial.X ^ (Fintype.card F ^ j) - Polynomial.X : Polynomial F) ≠ 0 := by
  have hq : 2 ≤ Fintype.card F := two_le_card F
  have hpos : 1 < Fintype.card F ^ j := by
    have h1 : Fintype.card F ^ 1 ≤ Fintype.card F ^ j :=
      Nat.pow_le_pow_right (by omega) hj
    simp only [pow_one] at h1
    omega
  intro h
  have hdeg := congrArg Polynomial.natDegree h
  have hdeg1 : (Polynomial.X ^ (Fintype.card F ^ j) - Polynomial.X : Polynomial F).natDegree
      = Fintype.card F ^ j := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      simp [Polynomial.natDegree_X_pow]
    simpa using hpos
  rw [hdeg1] at hdeg
  simp at hdeg

/-- **目标点分母非零**：`θ^(q^j) ≠ θ`（`j ≥ 1`）。 -/
theorem thetaG_pow_card_pow_sub_thetaG_ne_zero (j : ℕ) (hj : 1 ≤ j) :
    (thetaG F) ^ (Fintype.card F ^ j) - thetaG F ≠ 0 := by
  have hP := theta_pow_sub_X_polynomial_ne_zero F j hj
  have haeval := aeval_thetaG_ne_zero (F' := F) hP
  simpa [Polynomial.aeval_sub, Polynomial.aeval_X_pow] using haeval

end OmegaGen
end Positive
end FormalDerivativeSchanuel
