import FormalDerivativeRiemann.DedekindLogScale

/-! Translate Dirichlet log coordinates and retain the actual action of units,
including real signs and complex phases before applying the Gaussian. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem

theorem logFibre_unit (s : ℝ) (x : logSpace K) (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    logFibre s (logEmbedding K (Additive.ofMul u) + x) w =
      mult w * Real.log (w u) + logFibre s x w := by
  by_cases h : w = w₀
  · subst w
    simp only [logFibre, dite_eq_left, Pi.add_apply, Finset.sum_add_distrib,
      sum_logEmbedding_component]
    ring
  · simp [logFibre, h]

theorem fibreScale_unit (t : ℝ) (x : logSpace K) (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fibreScale I t (logEmbedding K (Additive.ofMul u) + x) w =
      w u * fibreScale I t x w := by
  rw [fibreScale, logFibre_unit, mul_add, inv_mul_cancel_left₀ mult_coe_ne_zero,
    Real.exp_add, Real.exp_log (Units.pos_at_place _ _)]
  rfl

theorem mixedGaussian_product (a : InfinitePlace K → ℝ) (z y : mixedSpace K) :
    mixedGaussian (fun w => normAtPlace w z * a w) y = mixedGaussian a (z * y) := by
  have hu (w : InfinitePlace K) :
      normAtPlace w (z * y) = normAtPlace w z * normAtPlace w y := map_mul _ _ _
  unfold mixedGaussian
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl ?_
    intro w _
    have h := hu w.val
    rw [normAtPlace_apply_of_isReal w.property (z * y), normAtPlace_apply_of_isReal w.property y,
      Real.norm_eq_abs, Real.norm_eq_abs] at h
    have he := congrArg (fun r : ℝ => (r : ℂ)) (congrArg (fun r : ℝ => r ^ 2) h)
    simp only [mul_pow, sq_abs, Complex.ofReal_mul, Complex.ofReal_pow] at he
    unfold realGaussian
    rw [Complex.ofReal_mul, he]
    congr 1
    ring
  · refine Finset.prod_congr rfl ?_
    intro w _
    have h := hu w.val
    rw [normAtPlace_apply_of_isComplex w.property (z * y),
      normAtPlace_apply_of_isComplex w.property y] at h
    unfold complexGaussian
    rw [h, Complex.ofReal_mul, Complex.ofReal_mul]
    congr 1
    ring

theorem mixedGaussian_unit (a : InfinitePlace K → ℝ) (u : (𝓞 K)ˣ) (y : mixedSpace K) :
    mixedGaussian (fun w : InfinitePlace K => w u * a w) y = mixedGaussian a (u • y) := by
  simpa only [normAtPlace_apply, unitSMul_smul] using
    mixedGaussian_product a (mixedEmbedding K (u : K)) y

theorem fibreGaussian_unit (t : ℝ) (x : logSpace K) (u : (𝓞 K)ˣ) (y : mixedSpace K) :
    mixedGaussian (fibreScale I t (logEmbedding K (Additive.ofMul u) + x)) y =
      mixedGaussian (fibreScale I t x) (u • y) := by
  rw [funext (fibreScale_unit I t x u), mixedGaussian_unit]

end FormalDerivativeRiemann.Dedekind
