import FormalDerivativeElementary.DifferenceDigits
import FormalDerivativeElementary.DifferenceFactorial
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

/-! ## 最初手算的四组坐标 -/

/-- 把主理想重数的整除判据直接写成元素形式。 -/
private theorem multiplicity_span_singleton_eq_two_of_pow_dvd
    {R : Type*} [CommRing R] [IsDomain R] {p d : R}
    (h₂ : p ^ 2 ∣ d) (h₃ : ¬p ^ 3 ∣ d) :
    multiplicity (Ideal.span {p}) (Ideal.span {d}) = 2 := by
  rw [Ideal.multiplicity_span_eq_multiplicity]
  exact multiplicity_eq_of_dvd_of_not_dvd (k := 2) h₂ h₃

/-- `F₂[T]` 中最初指定的四个点 `0,1,T,T+1`。 -/
noncomputable def f2ExplicitFourPoints : Fin 4 → Polynomial (ZMod 2) :=
  ![0, 1, Polynomial.X, Polynomial.X + 1]

/-- 用第 `0、1` 个系数给四点编码，编码恰好是下标。 -/
theorem f2ExplicitFourPoints_code (i : Fin 4) :
    (i : ℕ) = 2 * ((f2ExplicitFourPoints i).coeff 1).val +
      ((f2ExplicitFourPoints i).coeff 0).val := by
  fin_cases i <;>
    simp [f2ExplicitFourPoints, Polynomial.coeff_X_one, Polynomial.coeff_X_zero,
      Polynomial.coeff_one, ZMod.val_zero, ZMod.val_one]

/-- 这四个点互异。 -/
theorem f2ExplicitFourPoints_injective : Function.Injective f2ExplicitFourPoints := by
  intro i j h
  have h₀ := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
  have h₁ := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
  apply Fin.ext
  rw [f2ExplicitFourPoints_code i, f2ExplicitFourPoints_code j, h₀, h₁]

/-- 六点对差的乘积逐字展开为 `T²(T+1)²`。 -/
theorem f2_differenceProduct_explicitFourPoints :
    differenceProduct Finset.univ f2ExplicitFourPoints =
      Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 := by
  have hpairs : indexPairs (Finset.univ : Finset (Fin 4)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  rw [differenceProduct, hpairs]
  rw [Finset.prod_insert (by decide : (0, 1) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.prod_singleton]
  norm_num [f2ExplicitFourPoints, pairDifference]
  ring_nf
  rw [CharTwo.neg_eq]
  norm_num
  rw [show (2 : Polynomial (ZMod 2)) = 0 from CharTwo.two_eq_zero]

/-- `T³` 不整除差积，因为 `T²(T+1)²` 的 `T²` 系数为 `1`。 -/
theorem f2_not_X_pow_three_dvd_differenceProduct :
    ¬Polynomial.X ^ 3 ∣ differenceProduct Finset.univ f2ExplicitFourPoints := by
  rw [f2_differenceProduct_explicitFourPoints, Polynomial.X_pow_dvd_iff]
  intro h
  have h₂ := h 2 (by norm_num)
  rw [show Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 =
      (1 + (Polynomial.X + 2) * Polynomial.X) * Polynomial.X ^ 2 by ring] at h₂
  rw [Polynomial.coeff_mul_X_pow] at h₂
  simp at h₂

/-- 指定四点在 `(T)` 上的差积重数恰为 `2`。 -/
theorem f2_multiplicity_differenceProduct_explicitFourPoints :
    multiplicity f2XSpectrum.asIdeal
      (Ideal.span {differenceProduct Finset.univ f2ExplicitFourPoints}) = 2 := by
  rw [f2XSpectrum_asIdeal]
  apply multiplicity_span_singleton_eq_two_of_pow_dvd
  · rw [f2_differenceProduct_explicitFourPoints]
    exact ⟨(Polynomial.X + 1) ^ 2, by ring⟩
  · exact f2_not_X_pow_three_dvd_differenceProduct

/-- 高斯整数中的虚数单位 `i = ⟨0,1⟩`。 -/
def gaussianImaginaryI : GaussianInt := ⟨0, 1⟩

/-- `1+i` 的坐标形式。 -/
theorem gaussianOneAddI_eq_one_add_I :
    gaussianOneAddI = 1 + gaussianImaginaryI := by
  ext <;> simp [gaussianOneAddI, gaussianImaginaryI]

/-- 高斯整数中最初指定的四个点 `0,1,i,1+i`。 -/
def gaussianExplicitFourPoints : Fin 4 → GaussianInt :=
  ![0, 1, gaussianImaginaryI, gaussianOneAddI]

/-- 这四个点互异。 -/
theorem gaussianExplicitFourPoints_injective :
    Function.Injective gaussianExplicitFourPoints := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [gaussianExplicitFourPoints, gaussianImaginaryI, gaussianOneAddI,
      Zsqrtd.ext_iff]

/-- 六个点对差的乘积等于 `(-i)(1+i)²`。 -/
theorem gaussian_differenceProduct_explicitFourPoints :
    differenceProduct Finset.univ gaussianExplicitFourPoints =
      -gaussianImaginaryI * gaussianOneAddI ^ 2 := by
  have hpairs : indexPairs (Finset.univ : Finset (Fin 4)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  rw [differenceProduct, hpairs]
  rw [Finset.prod_insert (by decide : (0, 1) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.prod_singleton]
  ext <;>
    norm_num [gaussianExplicitFourPoints, gaussianImaginaryI, gaussianOneAddI,
      pairDifference, pow_two]

/-- 比较范数：`(1+i)³` 的范数为 `8`，不可能整除范数为 `4` 的差积。 -/
theorem gaussian_not_oneAddI_pow_three_dvd_differenceProduct :
    ¬gaussianOneAddI ^ 3 ∣ differenceProduct Finset.univ gaussianExplicitFourPoints := by
  rw [gaussian_differenceProduct_explicitFourPoints]
  rintro ⟨z, hz⟩
  have hn := congrArg Zsqrtd.norm hz
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hn
  norm_num [gaussianOneAddI, gaussianImaginaryI, Zsqrtd.norm, pow_succ] at hn
  have hnorm_ne : Zsqrtd.norm z ≠ 0 := by
    simp only [Zsqrtd.norm]
    intro hzero
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    have hzeq : z = 0 := by
      ext <;> assumption
    rw [hzeq] at hz
    have hz' : -gaussianImaginaryI * gaussianOneAddI ^ 2 = 0 := by
      simpa using hz
    have hIne : gaussianImaginaryI ≠ 0 := by
      intro hi
      have := congrArg Zsqrtd.im hi
      simp [gaussianImaginaryI] at this
    have hPine : gaussianOneAddI ≠ 0 := gaussianOneAddI_ne_zero
    exact mul_ne_zero (neg_ne_zero.mpr hIne) (pow_ne_zero 2 hPine) hz'
  have hnorm_nn : 0 ≤ Zsqrtd.norm z :=
    Zsqrtd.norm_nonneg (by norm_num : (-1 : ℤ) ≤ 0) z
  have hnorm_pos : 0 < Zsqrtd.norm z := lt_of_le_of_ne hnorm_nn (Ne.symm hnorm_ne)
  omega

/-- 指定四点在 `(1+i)` 上的差积重数恰为 `2`。 -/
theorem gaussian_multiplicity_differenceProduct_explicitFourPoints :
    multiplicity gaussianTwoSpectrum.asIdeal
      (Ideal.span {differenceProduct Finset.univ gaussianExplicitFourPoints}) = 2 := by
  rw [gaussianTwoSpectrum_asIdeal]
  apply multiplicity_span_singleton_eq_two_of_pow_dvd
  · rw [gaussian_differenceProduct_explicitFourPoints]
    exact ⟨-gaussianImaginaryI, by ring⟩
  · exact gaussian_not_oneAddI_pow_three_dvd_differenceProduct

/-- 整数中最初指定的四个点 `0,1,2,3`。 -/
def intExplicitFourPoints : Fin 4 → ℤ := ![0, 1, 2, 3]

/-- 这四个点互异。 -/
theorem intExplicitFourPoints_injective : Function.Injective intExplicitFourPoints := by
  decide

/-- `Fin 4` 点组与 `0,1,2,3` 的范围点组只相差索引等价。 -/
theorem intExplicitFourPoints_eq_range :
    ∀ i : Fin 4, intExplicitFourPoints i = ((i : ℕ) : ℤ) := by
  decide

/-- 指定整数四点的差积逐字算得 `12`。 -/
theorem int_differenceProduct_explicitFourPoints_eq_twelve :
    differenceProduct Finset.univ intExplicitFourPoints = 12 := by
  have hpairs : indexPairs (Finset.univ : Finset (Fin 4)) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
    decide
  rw [differenceProduct, hpairs]
  rw [Finset.prod_insert (by decide : (0, 1) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (0, 2) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (0, 3) ∉ ({(1, 2), (1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (1, 2) ∉ ({(1, 3), (2, 3)} :
      Finset (Fin 4 × Fin 4))),
    Finset.prod_insert (by decide : (1, 3) ∉ ({(2, 3)} : Finset (Fin 4 × Fin 4))),
    Finset.prod_singleton]
  norm_num [intExplicitFourPoints, pairDifference]

/-- 指定整数四点的差积就是 `0,1,2,3` 的阶乘差积。 -/
theorem int_differenceProduct_explicitFourPoints :
    differenceProduct Finset.univ intExplicitFourPoints =
      differenceProduct (Finset.range 4) (fun i => (i : ℤ)) := by
  rw [int_differenceProduct_explicitFourPoints_eq_twelve,
    differenceProduct_int_range_eq_prod_factorial]
  norm_num [Finset.prod_range_succ, Nat.factorial]

/-- 指定整数四点在 `(2)` 上的差积重数恰为 `2`。 -/
theorem int_multiplicity_differenceProduct_explicitFourPoints :
    multiplicity (intPrimeSpectrum 2 Nat.prime_two).asIdeal
      (Ideal.span {differenceProduct Finset.univ intExplicitFourPoints}) = 2 := by
  rw [int_differenceProduct_explicitFourPoints]
  exact multiplicity_differenceProduct_int_range_four

end FormalDerivativeElementary
