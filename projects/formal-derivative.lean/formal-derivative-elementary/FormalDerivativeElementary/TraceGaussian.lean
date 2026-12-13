import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Local Fourier factors for the real trace pairing, in ordinary Lebesgue measure. -/
namespace FormalDerivativeElementary

open Complex MeasureTheory
open scoped Real RealInnerProductSpace FourierTransform ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def tracePhase (t : ℝ) : ℂ :=
  Complex.exp (((-2 * π * t : ℝ) : ℂ) * Complex.I)

noncomputable def realGaussian (a x : ℝ) : ℂ :=
  Complex.exp (-(π : ℂ) * (a : ℂ)^2 * (x : ℂ)^2)

noncomputable def complexGaussian (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(2 * (π : ℂ) * (a : ℂ)^2) * (‖z‖ : ℂ)^2)

theorem tracePhase_add (s t : ℝ) : tracePhase (s+t) = tracePhase s * tracePhase t := by
  rw [tracePhase, tracePhase, tracePhase, mul_add, ofReal_add, add_mul, Complex.exp_add]

theorem realGaussian_integral {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫ x : ℝ, tracePhase (x*y) * realGaussian a x) =
      (a : ℂ)⁻¹ * realGaussian a⁻¹ y := by
  have hp : 0 < ((a : ℂ)^2).re := by rw [← ofReal_pow, ofReal_re]; positivity
  have h := congrFun (fourier_gaussian_pi hp) y
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  have hs : ((a : ℂ)^2) ^ (1/2 : ℂ) = (a : ℂ) := by
    have h' := congrArg Complex.ofReal (Real.sqrt_sq ha.le)
    rw [Real.sqrt_eq_rpow, ofReal_cpow (sq_nonneg a), ofReal_pow, ofReal_div, ofReal_one,
      ofReal_ofNat] at h'
    exact h'
  rw [hs, one_div] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [tracePhase, realGaussian, smul_eq_mul, mul_assoc]
  · rw [realGaussian, ofReal_inv, inv_pow, div_eq_mul_inv]

private lemma complexGaussian_constants (p a r : ℂ) (hp : p ≠ 0) (ha : a ≠ 0) :
    p / (2*p*a^2) * Complex.exp (-p^2 * (2*r)^2 / (2*p*a^2)) =
      (2*a^2)⁻¹ * Complex.exp (-(2*p*(a⁻¹)^2) * r^2) := by
  have h₁ : p / (2*p*a^2) = (2*a^2)⁻¹ := by field_simp
  have h₂ : -p^2 * (2*r)^2 / (2*p*a^2) = -(2*p*(a⁻¹)^2) * r^2 := by
    field_simp
  rw [h₁, h₂]

theorem complexGaussian_integral {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (∫ z : ℂ, tracePhase (2 * (z*w).re) * complexGaussian a z) =
      (2 * (a : ℂ)^2)⁻¹ * complexGaussian a⁻¹ w := by
  have hb : 0 < (2 * (π : ℂ) * (a : ℂ)^2).re := by
    rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ofReal_re]
    positivity
  have h := fourier_gaussian_innerProductSpace hb ((2 : ℝ) • conj w)
  rw [Real.fourier_eq', Complex.finrank_real_complex] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [real_inner_comm, real_inner_smul_left, Complex.inner, conj_conj]
    simp only [tracePhase, complexGaussian, smul_eq_mul]
  · rw [Nat.cast_ofNat, div_self (two_ne_zero' ℂ), cpow_one, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Complex.norm_conj, complexGaussian,
      ofReal_mul, ofReal_ofNat, ofReal_inv]
    exact complexGaussian_constants _ _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr ha.ne')

end FormalDerivativeElementary
