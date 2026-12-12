import FormalDerivativeRiemann.CanonicalException

/-!
# 实际 Euler 分子的次数与最高系数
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


variable {D E : Place F K →₀ ℤ} {P Q : Place F K} {b : ℤ}

open PowerSeries

variable {g k n : ℕ}

theorem placeZeta_numerator_degree_le (hfull : FullConstantField F K)
    (hdeg : trueDegreeOf F K E = 2 * (g : ℤ) - 2)
    (hrr : ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - g + Module.finrank F (trueRiemannRochSpace F K (E-D)))
    {A : ℂ[X]} (ha : placeZetaSer F K * (1 - X) * (1 - C (Fintype.card F : ℂ) * X) =
      (A : PowerSeries ℂ)) : A.natDegree ≤ 2*g := by
  have hq : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  have h (i : ℕ) (hi : 2 * (g : ℤ) - 2 < i) :=
    euler_coeff_above_canonical F K hfull hdeg hrr hi
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← Polynomial.coeff_coe, ← ha]
  apply mul_right_cancel₀ hq
  rw [zero_mul]
  by_cases hi1 : i = 1
  · subst i
    have hg : g = 0 := by omega
    subst g
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    norm_num [coeff_zero_eq_constantCoeff, constantCoeff_placeZetaSer] at h0 h1
    have hh : (Fintype.card (TrueEffectiveClass F K 0) : ℂ) = 1 := by
      apply mul_right_cancel₀ hq
      rw [one_mul]
      exact h0.symm
    rw [hh, one_mul] at h1
    let q := (Fintype.card F : ℂ)
    have hh' : coeff 1 (placeZetaSer F K * (1-X) * (1-C q*X)) =
        coeff 1 (placeZetaSer F K) - (q+1) := by
      have heq : placeZetaSer F K * (1-X) * (1-C q*X) =
          placeZetaSer F K - C (q+1) * (placeZetaSer F K * X^1) +
            C q * (placeZetaSer F K * X^2) := by
        rw [map_add, map_one]; ring
      rw [heq, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow' _ 1,
        coeff_mul_X_pow' _ 2]
      norm_num [coeff_zero_eq_constantCoeff, constantCoeff_placeZetaSer]
    rw [hh', sub_mul, h1]
    unfold q; ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  rw [Nat.add_comm 2 j, step_one_coefficient, add_mul, sub_mul, mul_assoc, mul_assoc,
    h (j+2) (by omega), h (j+1) (by omega), h j (by omega),
    show j+2+1-g = j+1-g+2 by omega, show j+1+1-g = j+1-g+1 by omega,
    pow_add _ (j+1-g) 2, pow_succ]
  ring

theorem placeZeta_numerator_top (hfull : FullConstantField F K)
    (he : OnTruePlaces F K E) (hdeg : trueDegreeOf F K E = 2 * (g : ℤ) - 2)
    (hrr : ∀ D, OnTruePlaces F K D →
        (Module.finrank F (trueRiemannRochSpace F K D) : ℤ) =
          trueDegreeOf F K D + 1 - g + Module.finrank F (trueRiemannRochSpace F K (E-D)))
    {A : ℂ[X]} (ha : placeZetaSer F K * (1 - X) * (1 - C (Fintype.card F : ℂ) * X) =
      (A : PowerSeries ℂ)) : A.coeff (2*g) = (Fintype.card F : ℂ)^g := by
  rw [← Polynomial.coeff_coe, ← ha]
  cases g with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, constantCoeff_placeZetaSer]
  | succ k =>
    have hq : (Fintype.card F : ℂ) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
    have h (i : ℕ) (hi : 2 * ((k+1 : ℕ) : ℤ) - 2 < i) :=
      euler_coeff_above_canonical F K hfull hdeg hrr hi
    apply mul_right_cancel₀ hq
    rw [show 2*(k+1) = 2*k+2 by omega, step_one_coefficient, add_mul, sub_mul,
      mul_assoc, mul_assoc, h (2*k+2) (by omega), h (2*k+1) (by omega),
      euler_coeff_canonical F K hfull he hdeg hrr,
      show 2*k+2+1-(k+1) = k+2 by omega, show 2*k+1+1-(k+1) = k+1 by omega,
      pow_add _ k 2, pow_succ]
    ring

theorem placeZeta_numerator_invariants (hfull : FullConstantField F K)
    {A : ℂ[X]} (ha : placeZetaSer F K * (1 - X) * (1 - C (Fintype.card F : ℂ) * X) =
      (A : PowerSeries ℂ)) :
    ∃ g : ℕ, A.natDegree = 2*g ∧ A.leadingCoeff = (Fintype.card F : ℂ)^g := by
  obtain ⟨g, E, he, hdeg, hrr⟩ := functionField_riemann_roch F K hfull
  have ht := placeZeta_numerator_top F K hfull he hdeg hrr ha
  have hd := le_antisymm (placeZeta_numerator_degree_le F K hfull hdeg hrr ha)
    (Polynomial.le_natDegree_of_ne_zero (by rw [ht]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')))
  exact ⟨g, hd, by rw [Polynomial.leadingCoeff, hd, ht]⟩

end FormalDerivativeRiemann.GeneralFunctionField
