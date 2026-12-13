import FormalDerivativeRiemann.DedekindClassOrbit

/-! The log coordinate of a complex place already includes its multiplicity.
Both types of place contribute a single factor two to the Mellin density. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem MeasureTheory

noncomputable def placeDensity (w : InfinitePlace K) (s : ℝ) : ℂ :=
  if IsReal w then realPlaceProfile (Real.exp s) else complexPlaceProfile (Real.exp s)

theorem realPlaceProfile_axis {w : InfinitePlace K} (h : IsReal w) (s : ℝ) :
    placeDensity w s = 2 * realGaussian (Real.exp ((mult w : ℝ)⁻¹ * s)) 1 := by
  rw [placeDensity, if_pos h, h.mult_eq_one, realPlaceProfile, normExponential,
    Real.rpow_two, realGaussian]
  simp only [Nat.cast_one, inv_one, one_mul, Complex.ofReal_one, one_pow, mul_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, neg_mul]

theorem complexPlaceProfile_axis {w : InfinitePlace K} (h : IsComplex w) (s : ℝ) :
    placeDensity w s = 2 * complexGaussian (Real.exp ((mult w : ℝ)⁻¹ * s)) 1 := by
  have hs : Real.exp ((2 : ℝ)⁻¹ * s) ^ 2 = Real.exp s := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [placeDensity, if_neg (not_isReal_iff_isComplex.mpr h), h.mult_eq_two,
    complexPlaceProfile, normExponential, complexGaussian]
  simp only [Nat.cast_ofNat, norm_one, Complex.ofReal_one, one_pow, mul_one,
    ← Complex.ofReal_pow, hs]
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

theorem placeDensity_product (z : InfinitePlace K → ℝ) :
    (∏ w, placeDensity w (z w)) = (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) *
      mixedGaussian (fun w => Real.exp ((mult w : ℝ)⁻¹ * z w)) 1 := by
  rw [prod_eq_prod_mul_prod]
  simp only [realPlaceProfile_axis (Subtype.prop _), complexPlaceProfile_axis (Subtype.prop _),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mixedGaussian, Prod.fst_one,
    Prod.snd_one, Pi.one_apply, pow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem radialGaussian_product (u : ℝ) (x : logSpace K) :
    (∏ w, placeDensity w (logFibre (Real.log u) x w)) =
      (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) * radialGaussian u x :=
  placeDensity_product (logFibre (Real.log u) x)

theorem orbitProfile_place_integral (K : Type*) [Field K] [NumberField K] (u : ℝ) :
    (∫ x : logSpace K, ∏ w, placeDensity w
      (logFibre (Real.log (|(discr K : ℝ)| ^ (-(1:ℝ)/2) * u)) x w)) =
      (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) * orbitProfile K u := by
  simp_rw [radialGaussian_product, integral_const_mul, orbitProfile]

end FormalDerivativeRiemann.Dedekind
