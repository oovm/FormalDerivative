import FormalDerivativeRiemann.DedekindBandStepIntegral

/-! Compute the Mellin tail on the original half-plane using the same power and step functions as in the one-sided bound. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory
variable (K : Type*) [Field K] [NumberField K]

noncomputable def bandIntegrand (a C : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (primeBandKernel K a C t : ℂ) * (t:ℂ)^(-(s+1))

theorem bandIntegrand_split (a C : ℝ) (s : ℂ) :
    bandIntegrand K a C s =ᵐ[volume.restrict (Set.Ioi (1:ℝ))]
      fun t : ℝ => (C:ℂ) * (t:ℂ)^((a:ℂ)-(s+1)) - primeStep K t * (t:ℂ)^(-(s+1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := zero_lt_one.trans ht
  rw [bandIntegrand, eq_sub_iff_add_eq.mpr (primeBandKernel_exact K a C t),
    ofReal_mul,ofReal_cpow hp.le,sub_mul,mul_assoc,← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hp.ne')]
  rw [sub_eq_add_neg (a:ℂ)]

theorem bandIntegrand_integrable {a : ℝ} (C : ℝ) {s : ℂ} (hs : 1 < s.re) (ha : a < s.re) :
    IntegrableOn (bandIntegrand K a C s) (Set.Ioi 1) volume := by
  have he : ((a:ℂ)-(s+1)).re < -1 := by rw [sub_re,ofReal_re,add_re,one_re]; linarith
  have hp := (integrableOn_Ioi_cpow_of_lt he zero_lt_one).const_mul (C:ℂ)
  exact (hp.sub (primeStep_tail_integrable K hs)).congr (bandIntegrand_split K a C s).symm

theorem bandMellin_formula {a : ℝ} (C : ℝ) {s : ℂ} (hs : 1 < s.re) (ha : a < s.re) :
    (∫ t in Set.Ioi (1:ℝ), bandIntegrand K a C s t) =
      (C:ℂ)/(s-a) + (logDeriv (continuedZeta K) s + riemannZeta s)/s := by
  have he : ((a:ℂ)-(s+1)).re < -1 := by rw [sub_re,ofReal_re,add_re,one_re]; linarith
  have hp := (integrableOn_Ioi_cpow_of_lt he zero_lt_one).const_mul (C:ℂ)
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have hi := primeStep_tail_series K hs
  rw [primeDeviation_series K hs] at hi
  have hv := (eq_div_iff hn).mpr ((mul_comm _ s).trans hi)
  rw [integral_congr_ae (bandIntegrand_split K a C s),integral_sub hp (primeStep_tail_integrable K hs),
    integral_const_mul,integral_Ioi_cpow_of_lt he zero_lt_one,ofReal_one,one_cpow,hv,
    show (a:ℂ)-(s+1)+1 = -(s-a) by ring,div_neg]
  ring

end FormalDerivativeRiemann.Dedekind
