import FormalDerivativeElementary.DifferenceFactorial

/-!
# E3 删除互异条件后的失败例

取三个相同的整数点 `0,0,0`。点对差全为零，差积也是零；按 mathlib 的约定，
零理想的有限素理想重数为 `0`。但每层的三个点都属于同一剩余类，
因而有三个同余点对，`n=3,Q=2` 的 balanced 下界在第一层就给出 `1`。
所以删除“点互异/点对差非零”后，分层求和公式和差积下界都不再成立。
-/

namespace FormalDerivativeElementary

open Finset IsDedekindDomain HeightOneSpectrum Ideal

attribute [local instance] Classical.propDecidable

/-- 三个不正则的点：全部为零。 -/
def repeatedZeroPoints : Fin 3 → ℤ := fun _ => 0

private theorem repeatedZero_differenceProduct :
    differenceProduct Finset.univ repeatedZeroPoints = 0 := by
  have hpairs : indexPairs (Finset.univ : Finset (Fin 3)) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [differenceProduct, hpairs]
  rw [Finset.prod_insert (by decide : (0, 1) ∉ ({(0, 2), (1, 2)} :
      Finset (Fin 3 × Fin 3))),
    Finset.prod_insert (by decide : (0, 2) ∉ ({(1, 2)} :
      Finset (Fin 3 × Fin 3))),
    Finset.prod_singleton]
  simp [pairDifference, repeatedZeroPoints]

/-- 零差积的有限理想重数按定义为 `0`。 -/
theorem repeatedZero_multiplicity_differenceProduct :
    multiplicity (intPrimeSpectrum 2 Nat.prime_two).asIdeal
      (Ideal.span {differenceProduct Finset.univ repeatedZeroPoints}) = 0 := by
  rw [repeatedZero_differenceProduct]
  have hzero : Ideal.span {(0 : ℤ)} = (⊥ : Ideal ℤ) := by simp
  rw [hzero]
  exact multiplicity_zero_right (intPrimeSpectrum 2 Nat.prime_two).asIdeal

/-- 三个相同点在 `(2)` 的第一层产生三个同余点对。 -/
theorem repeatedZero_residuePairCountAt_one :
    residuePairCountAt (intPrimeSpectrum 2 Nat.prime_two) 1
      Finset.univ repeatedZeroPoints = 3 := by
  have hpairs : indexPairs (Finset.univ : Finset (Fin 3)) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  unfold residuePairCountAt
  rw [hpairs, Finset.card_filter]
  norm_num [pairDifference, repeatedZeroPoints,
    show (1 : ℕ) = 1 from rfl, pow_one, Ideal.mem_span_singleton]

/-- `Q=2,n=3` 时第一层的 balanced 下界为 `1`。 -/
theorem balancedPairLowerBound_two_three : balancedPairLowerBound 2 3 = 1 := by
  norm_num [balancedPairLowerBound, Finset.sum_range_succ]

/-- **删除互异条件后，第一层的下界失败：** 差积重数为 `0`，同余点对数却为 `3`。 -/
theorem repeatedZero_balanced_gt_multiplicity :
    balancedPairLowerBound 2 3 >
      multiplicity (intPrimeSpectrum 2 Nat.prime_two).asIdeal
        (Ideal.span {differenceProduct Finset.univ repeatedZeroPoints}) := by
  rw [repeatedZero_multiplicity_differenceProduct, balancedPairLowerBound_two_three]
  norm_num

/-- 同一反例也直接否定“零差积的重数等于各层同余点对数之和”。 -/
theorem repeatedZero_not_multiplicity_eq_sum_layers :
    ¬∑ k ∈ Ico 1 2, residuePairCountAt (intPrimeSpectrum 2 Nat.prime_two) k
        Finset.univ repeatedZeroPoints =
      multiplicity (intPrimeSpectrum 2 Nat.prime_two).asIdeal
        (Ideal.span {differenceProduct Finset.univ repeatedZeroPoints}) := by
  rw [repeatedZero_multiplicity_differenceProduct]
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    repeatedZero_residuePairCountAt_one]

end FormalDerivativeElementary
