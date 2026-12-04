import FormalDerivativeElementary.DifferenceDigits
import FormalDerivativeElementary.PolynomialFiniteQuotients
import FormalDerivativeElementary.SquarefreePairsExamples

/-!
# E3 的四点、两剩余类验收

对任意 `N(P)=2` 的素位，统一数字构造给出四个互异点，其差积重数为 `2`。
这覆盖整数 `(2)`、`F₂[T]` 的 `(T)` 与高斯整数的 `(1+i)`。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum

attribute [local instance] Classical.propDecidable

/-- `n=4,Q=2` 时，前三个正素幂层的总和为 `2`。 -/
theorem balanced_four_layers_two :
    ∑ k ∈ Finset.Ico 1 4, balancedPairLowerBound (2 ^ k) 4 = 2 := by
  norm_num [balancedPairLowerBound, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ]

/-- 任意剩余域基数为二的 Dedekind 素位都有四点最优见证。 -/
theorem exists_four_point_difference_valuation_two
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) (hQ : Nat.card (R ⧸ v.asIdeal) = 2) :
    ∃ a : ℕ → R, Function.Injective a ∧
      multiplicity v.asIdeal (Ideal.span {differenceProduct (Finset.range 4) a}) = 2 := by
  haveI : Finite (R ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI : Fintype (R ⧸ v.asIdeal) := Fintype.ofFinite _
  haveI : Finite (R ⧸ v.asIdeal ^ 4) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero 4 v.ne_bot)
  haveI : Fintype (R ⧸ v.asIdeal ^ 4) := Fintype.ofFinite _
  let Q := Nat.card (R ⧸ v.asIdeal)
  have hQpos : 0 < Q := by omega
  have hQlt : 1 < Q := by omega
  have hQlt4 : 1 < Q := hQlt
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let e : Fin Q ≃ R ⧸ v.asIdeal := zeroResidueEquiv v hQpos
  have he0 : e (zeroDigit hQpos) = 0 := zeroResidueEquiv_zero v hQpos
  let a := @digitPoint R _ v Q hQlt4 e π
  refine ⟨a, digitPoint_injective v hQlt4 e π he0 hπ, ?_⟩
  haveI : Fintype (R ⧸ v.asIdeal ^ 4) := inferInstance
  rw [multiplicity_differenceProduct_digitPoint_eq_balanced_sum
    (n := 4) v hQlt4 e π he0 hπ 4]
  rw [show Q = 2 from hQ]
  exact balanced_four_layers_two

/-- `F₂[T]` 的素位 `(T)` 有四点最优见证。 -/
theorem f2_exists_four_point_difference_valuation_two :
    ∃ a : ℕ → Polynomial (ZMod 2), Function.Injective a ∧
      multiplicity f2XSpectrum.asIdeal
        (Ideal.span {differenceProduct (Finset.range 4) a}) = 2 := by
  letI : Ring.HasFiniteQuotients (Polynomial (ZMod 2)) :=
    polynomial_hasFiniteQuotients (ZMod 2)
  exact exists_four_point_difference_valuation_two f2XSpectrum f2NatCard_quotient_X

/-- 高斯整数的素位 `(1+i)` 有四点最优见证。 -/
theorem gaussian_exists_four_point_difference_valuation_two :
    ∃ a : ℕ → GaussianInt, Function.Injective a ∧
      multiplicity gaussianTwoSpectrum.asIdeal
        (Ideal.span {differenceProduct (Finset.range 4) a}) = 2 :=
  exists_four_point_difference_valuation_two gaussianTwoSpectrum
    natCard_quotient_gaussianTwoSpectrum

end FormalDerivativeElementary
