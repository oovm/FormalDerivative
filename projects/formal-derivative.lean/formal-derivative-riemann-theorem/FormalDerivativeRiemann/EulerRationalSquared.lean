import FormalDerivativeRiemann.EvenDegreeShift

/-!
# 从高次除子递推得到实际 Euler 级数的有理性
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

open PowerSeries

/-- 递推对应的有限差分只有有限支撑。 -/
theorem polynomial_of_eventual_zero (S : PowerSeries ℂ) (N : ℕ)
    (h : ∀ n ≥ N, coeff n S = 0) : (↑(trunc N S) : PowerSeries ℂ) = S := by
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact (h n (by omega)).symm

theorem step_two_coefficient (Z : PowerSeries ℂ) (q : ℂ) (n : ℕ) :
    coeff (n+4) (Z * (1 - X^2) * (1 - C (q^2) * X^2)) =
      coeff (n+4) Z - (q^2+1) * coeff (n+2) Z + q^2 * coeff n Z := by
  have he : Z * (1 - X^2) * (1 - C (q^2) * X^2) =
      Z - C (q^2+1) * (Z * X^2) + C (q^2) * (Z * X^4) := by
    rw [map_add, map_one]
    ring
  rw [he, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow' Z 2,
    coeff_mul_X_pow' Z 4, ite_eq_left (by omega), ite_eq_left (by omega),
    show n+4-2 = n+2 by omega, show n+4-4 = n by omega]

/-- 分母暂时保留两种奇偶性；没有预设一次点、一次除子或 ζ 有理性。 -/
theorem placeZeta_rational_squared (hfull : FullConstantField F K) :
    ∃ P : ℂ[X], P.coeff 0 = 1 ∧
      placeZetaSer F K * (1 - X^2) * (1 - C ((Fintype.card F : ℂ)^2) * X^2) =
        (P : PowerSeries ℂ) := by
  obtain ⟨N, h⟩ := euler_coeff_step_two F K hfull
  let S := placeZetaSer F K * (1 - X^2) * (1 - C ((Fintype.card F : ℂ)^2) * X^2)
  have ht : (↑(trunc (N+4) S) : PowerSeries ℂ) = S := by
    apply polynomial_of_eventual_zero
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [Nat.add_comm, step_two_coefficient]
    exact h j (by omega)
  refine ⟨trunc (N+4) S, ?_, ht.symm⟩
  rw [← Polynomial.coeff_coe, ht, coeff_zero_eq_constantCoeff]
  simp [S, constantCoeff_placeZetaSer]

end FormalDerivativeRiemann.GeneralFunctionField
