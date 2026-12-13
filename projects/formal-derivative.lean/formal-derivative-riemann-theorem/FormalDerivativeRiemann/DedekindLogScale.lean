import FormalDerivativeRiemann.DedekindPuncturedTheta
import FormalDerivativeRiemann.DedekindLogWeight

/-! Weighted logarithmic coordinates on each positive norm fibre.
The omitted place carries the prescribed total, also in unit rank zero. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

noncomputable def logFibre (s : ℝ) (x : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then s - ∑ i, x i else x ⟨w, h⟩

theorem sum_logFibre (s : ℝ) (x : logSpace K) : ∑ w, logFibre s x w = s := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have he (i : {w : InfinitePlace K // w ≠ w₀}) : logFibre s x i.val = x i := by
    simp [logFibre, i.property]
  simp only [he]
  simp [logFibre]

noncomputable def fibreScale (t : ℝ) (x : logSpace K) (w : InfinitePlace K) : ℝ :=
  Real.exp ((mult w : ℝ)⁻¹ * logFibre (Real.log (t / traceVolume I)) x w)

theorem fibreScale_pos (t : ℝ) (x : logSpace K) (w : InfinitePlace K) :
    0 < fibreScale I t x w := Real.exp_pos _

theorem thetaScale_fibreScale {t : ℝ} (ht : 0 < t) (x : logSpace K) :
    thetaScale I (fibreScale I t x) = t := by
  have hI := traceVolume_pos I
  simp only [thetaScale, archScale, fibreScale, ← Real.exp_nat_mul,
    mul_inv_cancel_left₀ mult_coe_ne_zero, ← Real.exp_sum, sum_logFibre]
  rw [Real.exp_log (div_pos ht hI), mul_div_cancel₀ _ hI.ne']

theorem fibreScale_dual (t : ℝ) (x : logSpace K) :
    fibreScale (tracePartner I) t⁻¹ (-x) = (fibreScale I t x)⁻¹ := by
  have hi : traceVolume (tracePartner I) = (traceVolume I)⁻¹ :=
    eq_inv_of_mul_eq_one_left (traceVolume_mul I)
  funext w
  have hn (s : ℝ) : logFibre (-s) (-x) w = -logFibre s x w := by
    by_cases h : w = w₀
    · simp [logFibre, h, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
    · simp [logFibre, h]
  rw [Pi.inv_apply, fibreScale, fibreScale, hi, inv_div_inv, ← inv_div, Real.log_inv, hn,
    mul_neg, Real.exp_neg]

noncomputable def fibreTheta (t : ℝ) (x : logSpace K) : ℂ :=
  puncturedTheta I (fibreScale I t x)

/-- Pointwise reciprocity in the orientation required for the class integral. -/
theorem fibreTheta_reciprocal {t : ℝ} (ht : 0 < t) (x : logSpace K) :
    fibreTheta I (1 / t) x + 1 =
      (t : ℂ) * (fibreTheta (tracePartner I) t (-x) + 1) := by
  have h := puncturedTheta_poisson I _ (fibreScale_pos I t⁻¹ x)
  rw [thetaScale_fibreScale I (inv_pos.mpr ht), ← fibreScale_dual, inv_inv,
    Complex.ofReal_inv, inv_inv] at h
  rw [one_div, fibreTheta, fibreTheta, add_comm, h, add_comm (1 : ℂ)]

end FormalDerivativeRiemann.Dedekind
