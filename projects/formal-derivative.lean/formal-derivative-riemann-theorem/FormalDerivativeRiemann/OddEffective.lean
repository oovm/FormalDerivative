import FormalDerivativeRiemann.EvenConvolution

/-!
# 实际 Euler 系数的增长与奇数层全空的矛盾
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


theorem eventually_effective_growth (hfull : FullConstantField F K) :
    ∃ N : ℕ, ∀ n ≥ N,
      Fintype.card (TrueEffectiveDivisorsOfDegree F K (n+2)) =
        Fintype.card (TrueEffectiveDivisorsOfDegree F K n) * Fintype.card F ^ 2 +
          Fintype.card (TrueEffectiveClass F K n) * (Fintype.card F + 1) := by
  obtain ⟨T, ht, hd⟩ := exists_degree_two_divisor F K hfull
  obtain ⟨N, k, h⟩ := exists_stable_euler_coeff F K hfull
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs := effectiveClass_card_eq_of_shift F K ht
    (show trueDegreeOf F K T = ((N+(j+2) : ℕ) : ℤ) - (N+j : ℕ) by omega)
    (h j).1 (h (j+2)).1
  have hq : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  rw [Nat.add_assoc N j 2]
  apply Nat.cast_injective (R := ℂ)
  push_cast
  rw [← coeff_placeZetaSer_eq_card_trueEffectiveDivisors,
    ← coeff_placeZetaSer_eq_card_trueEffectiveDivisors]
  apply mul_right_cancel₀ hq
  rw [add_mul, mul_right_comm (PowerSeries.coeff _ _) _ ((Fintype.card F : ℂ) - 1),
    (h (j+2)).2, (h j).2, ← hs, ← Nat.add_assoc k j 2, pow_add _ (k+j) 2]
  ring

private theorem sum_even_pairs (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- 若所有奇数层都空，次数为 2n 的 Euler 递推在右侧只剩 n 项。 -/
theorem even_convolution_of_no_odd
    (h : ∀ i : ℕ, ¬ Nonempty (TrueEffectiveDivisorsOfDegree F K (2*i+1))) (n : ℕ) :
    2*n * Fintype.card (TrueEffectiveDivisorsOfDegree F K (2*n)) =
      ∑ i ∈ range n, (∑ d ∈ (2*(i+1)).divisors, d * placeCount F K d) *
        Fintype.card (TrueEffectiveDivisorsOfDegree F K (2*(n-(i+1)))) := by
  rw [effectiveDivisor_count_recurrence, sum_even_pairs]
  refine sum_congr rfl fun i hi => ?_
  have hz : (∑ d ∈ (2*i+1).divisors, d * placeCount F K d) = 0 := by
    by_contra hn
    exact h i (effective_of_positive_count F K (by omega : 0 < 2*i+1) (Nat.pos_of_ne_zero hn))
  rw [hz, zero_mul, zero_add, show 2*i+1+1 = 2*(i+1) by omega, Nat.mul_sub_left_distrib]

/-- 用两条独立的算术约束排除奇数层全空。 -/
theorem exists_odd_effective (hfull : FullConstantField F K) :
    ∃ i : ℕ, Nonempty (TrueEffectiveDivisorsOfDegree F K (2*i+1)) := by
  obtain ⟨N, hg⟩ := eventually_effective_growth F K hfull
  obtain ⟨L, hl⟩ := eventually_effective_even F K hfull
  obtain ⟨C, M, hu⟩ := exists_fixed_count_upper F hfull
  let T := N+L+M+2*C+1
  by_contra h
  rw [not_exists] at h
  refine impossible_even_convolution
    (fun i => Fintype.card (TrueEffectiveDivisorsOfDegree F K (2*i)))
    (fun i => ∑ d ∈ (2*i).divisors, d * placeCount F K d)
    (Fintype.card F ^ 2) T (one_le_pow₀ Fintype.card_pos)
    (Fintype.card_pos_iff.mpr (hl T (by unfold T; omega))) ?_ ?_
    (even_convolution_of_no_odd F K h)
  · intro i hi
    rw [Nat.mul_succ, hg (2*i) (by unfold T at hi; omega)]
    exact Nat.le_add_right _ _
  · intro i hi
    let m := Fintype.card F ^ i
    have hm : i < m := Nat.lt_pow_self Fintype.one_lt_card
    unfold T at hi
    have hq : Fintype.card F ^ (2*i) = m^2 := by rw [Nat.mul_comm, pow_mul]
    have hu' := hu m (2*i) (by omega) (by omega) hq
    rw [← pow_mul, hq]
    have hcm : 2*C*m ≤ m*m := Nat.mul_le_mul_right _ (by omega)
    nlinarith only [hu', hcm]

end FormalDerivativeRiemann.GeneralFunctionField
