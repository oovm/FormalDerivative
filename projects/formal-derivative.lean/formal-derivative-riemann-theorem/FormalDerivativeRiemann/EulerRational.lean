import FormalDerivativeRiemann.OddEffective

/-!
# 一次有符号除子与一般函数域 ζ 的标准分母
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

/-- 不要求一次点。奇次有效除子减去二次除子的适当倍数即可。 -/
theorem exists_degree_one_divisor (hfull : FullConstantField F K) :
    ∃ T, OnTruePlaces F K T ∧ trueDegreeOf F K T = 1 := by
  obtain ⟨i, ⟨D⟩⟩ := exists_odd_effective F K hfull
  obtain ⟨T, ht, hd⟩ := exists_degree_two_divisor F K hfull
  refine ⟨D.val - i • T, ?_, ?_⟩
  · intro P hp
    rw [Finsupp.sub_apply, Finsupp.smul_apply, D.property.1.2 P hp, ht P hp, smul_zero, sub_zero]
  rw [true_degree_sub, D.property.2, trueDegreeOf_nsmul_graph, hd]
  omega

/-- 一次平移消去奇偶性。系数递推直接应用于原来的位置 Euler 级数。 -/
theorem euler_coeff_step_one (hfull : FullConstantField F K) :
    ∃ N : ℕ, ∀ n ≥ N,
      coeff (n+2) (placeZetaSer F K) -
        ((Fintype.card F : ℂ) + 1) * coeff (n+1) (placeZetaSer F K) +
        (Fintype.card F : ℂ) * coeff n (placeZetaSer F K) = 0 := by
  obtain ⟨T, ht, hd⟩ := exists_degree_one_divisor F K hfull
  obtain ⟨N, k, h⟩ := exists_stable_euler_coeff F K hfull
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs (l : ℕ) := effectiveClass_card_eq_of_shift F K ht
    (show trueDegreeOf F K T = ((N+(l+1) : ℕ) : ℤ) - (N+l : ℕ) by omega)
    (h l).1 (h (l+1)).1
  have hq : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  apply mul_right_cancel₀ hq
  rw [zero_mul, add_mul, sub_mul, mul_assoc, mul_assoc, Nat.add_assoc N j 2, Nat.add_assoc N j 1,
    (h (j+2)).2, (h (j+1)).2, (h j).2, ← hs (j+1), ← hs j, ← Nat.add_assoc k j 2,
    ← Nat.add_assoc k j 1, pow_add _ (k+j) 2, pow_succ]
  ring

theorem step_one_coefficient (Z : PowerSeries ℂ) (q : ℂ) (n : ℕ) :
    coeff (n+2) (Z * (1 - X) * (1 - C q * X)) =
      coeff (n+2) Z - (q+1) * coeff (n+1) Z + q * coeff n Z := by
  have he : Z * (1 - X) * (1 - C q * X) =
      Z - C (q+1) * (Z * X^1) + C q * (Z * X^2) := by
    rw [map_add, map_one]
    ring
  rw [he, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow' Z 1,
    coeff_mul_X_pow' Z 2, ite_eq_left (by omega), ite_eq_left (by omega),
    show n+2-1 = n+1 by omega, show n+2-2 = n by omega]

/-- 标准分母的有理性。仅需完整常数域，不输入点数界、函数方程或根的模长。 -/
theorem placeZeta_rational (hfull : FullConstantField F K) :
    ∃ P : ℂ[X], P.coeff 0 = 1 ∧
      placeZetaSer F K * (1 - X) * (1 - C (Fintype.card F : ℂ) * X) =
        (P : PowerSeries ℂ) := by
  obtain ⟨N, h⟩ := euler_coeff_step_one F K hfull
  let S := placeZetaSer F K * (1 - X) * (1 - C (Fintype.card F : ℂ) * X)
  have ht : (↑(trunc (N+2) S) : PowerSeries ℂ) = S := by
    apply polynomial_of_eventual_zero
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_comm, step_one_coefficient]
    exact h j (by omega)
  refine ⟨trunc (N+2) S, ?_, ht.symm⟩
  rw [← Polynomial.coeff_coe, ht, coeff_zero_eq_constantCoeff]
  simp [S, constantCoeff_placeZetaSer]

end FormalDerivativeRiemann.GeneralFunctionField
