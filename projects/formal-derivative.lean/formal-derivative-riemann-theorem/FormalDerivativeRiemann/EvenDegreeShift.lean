import FormalDerivativeRiemann.StableEulerClasses

/-!
# 从实际点数构造偶数次数的除子与二次平移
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

theorem effective_of_positive_count {r : ℕ} (hr : 0 < r)
    (hp : 0 < ∑ d ∈ r.divisors, d * placeCount F K d) :
    Nonempty (TrueEffectiveDivisorsOfDegree F K r) := by
  have h := effectiveDivisor_count_recurrence F K r
  have h0 : Fintype.card (TrueEffectiveDivisorsOfDegree F K 0) = 1 := by
    rw [card_trueEffectiveDivisorsOfDegree, card_effectiveDivisorsOfDegree_zero]
  have he : 0 < r * Fintype.card (TrueEffectiveDivisorsOfDegree F K r) := by
    rw [h]
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨r-1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hr, Nat.sub_self, h0, mul_one]
    exact hp
  exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by intro hz; simp [hz] at he))

theorem eventually_effective_even (hfull : FullConstantField F K) :
    ∃ N : ℕ, ∀ n ≥ N, Nonempty (TrueEffectiveDivisorsOfDegree F K (2*n)) := by
  obtain ⟨C, M, h⟩ := exists_square_point_error F hfull
  refine ⟨C+M+1, ?_⟩
  intro n hn
  let m := Fintype.card F ^ n
  have hm : n < m := Nat.lt_pow_self Fintype.one_lt_card
  have hq : Fintype.card F ^ (2*n) = m^2 := by rw [Nat.mul_comm, pow_mul]
  have hr : 0 < 2*n := by omega
  apply effective_of_positive_count F K hr
  have hu := (abs_le.mp (h m (2*n) hr (by omega) hq)).1
  have ht : (C : ℝ) * m ≤ (m : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show C ≤ m by omega)) (by positivity)
  by_contra! hz
  have he := Nat.eq_zero_of_le_zero hz
  rw [he, Nat.cast_zero] at hu
  linarith

/-- 不预设一次点。相邻两层的有效除子相减，得到真实的二次有符号除子。 -/
theorem exists_degree_two_divisor (hfull : FullConstantField F K) :
    ∃ T, OnTruePlaces F K T ∧ trueDegreeOf F K T = 2 := by
  obtain ⟨N, h⟩ := eventually_effective_even F K hfull
  obtain ⟨D⟩ := h N le_rfl
  obtain ⟨E⟩ := h (N+1) (Nat.le_succ _)
  refine ⟨E.val - D.val, ?_, ?_⟩
  · intro P hp
    rw [Finsupp.sub_apply, E.property.1.2 P hp, D.property.1.2 P hp, sub_zero]
  rw [true_degree_sub, E.property.2, D.property.2]
  omega

/-- ζ 系数的每个奇偶子列满足同一个二阶差分方程。 -/
theorem euler_coeff_step_two (hfull : FullConstantField F K) :
    ∃ N : ℕ, ∀ n ≥ N,
      PowerSeries.coeff (n+4) (placeZetaSer F K) -
        ((Fintype.card F : ℂ)^2 + 1) * PowerSeries.coeff (n+2) (placeZetaSer F K) +
        (Fintype.card F : ℂ)^2 * PowerSeries.coeff n (placeZetaSer F K) = 0 := by
  obtain ⟨T, ht, hd⟩ := exists_degree_two_divisor F K hfull
  obtain ⟨N, k, h⟩ := exists_stable_euler_coeff F K hfull
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs (l : ℕ) := effectiveClass_card_eq_of_shift F K ht
    (show trueDegreeOf F K T = ((N+(l+2) : ℕ) : ℤ) - (N+l : ℕ) by omega)
    (h l).1 (h (l+2)).1
  have hq : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  apply mul_right_cancel₀ hq
  rw [zero_mul, add_mul, sub_mul, mul_assoc, mul_assoc, Nat.add_assoc N j 4, Nat.add_assoc N j 2,
    (h (j+4)).2, (h (j+2)).2, (h j).2, ← hs (j+2), ← hs j, ← Nat.add_assoc k j 4,
    ← Nat.add_assoc k j 2, pow_add, pow_add _ (k+j) 2]
  ring

end FormalDerivativeRiemann.GeneralFunctionField
