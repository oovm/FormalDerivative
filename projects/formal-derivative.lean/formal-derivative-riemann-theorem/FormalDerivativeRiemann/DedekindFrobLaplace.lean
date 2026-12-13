import FormalDerivativeRiemann.DedekindFrobDirichletBound
import FormalDerivativeElementary.NormalWindowReflection

/-! Transform the actual Gaussian place sum by integrating in its center and summing absolute integrals. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

open scoped NNReal

variable {L : Type*} [Field L] [NumberField L]

noncomputable def placeLaplace (g : L ≃ₐ[ℚ] L) (z : ℂ) : ℂ :=
  ∑' p : ℕ, (placeLogWeight g p : ℂ) * Complex.exp (-z * Real.log p)

theorem placeLaplace_summable (g : L ≃ₐ[ℚ] L) {z : ℂ} (hz : 0 < z.re) :
    Summable fun p : ℕ => (placeLogWeight g p : ℂ) * Complex.exp (-z * Real.log p) := by
  apply Summable.of_norm
  have hn (p : ℕ) : ‖(placeLogWeight g p : ℂ)‖ = placeLogWeight g p := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (placeLogWeight_mem g p).1]
  simpa only [norm_mul,hn,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using! placeLogWeight_summable g hz

theorem movingPlace_norm_sum (g : L ≃ₐ[ℚ] L) (v : ℝ≥0) (b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Summable fun p : ℕ => ∫ Y : ℝ,
      ‖(movingPlaceTerm g v b Y p : ℂ) * Complex.exp (-z * Y)‖ := by
  have hn (p : ℕ) : ‖(placeLogWeight g p : ℂ)‖ = placeLogWeight g p := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (placeLogWeight_mem g p).1]
  simp_rw [movingPlaceTerm,Complex.ofReal_mul,mul_assoc,norm_mul (↑(placeLogWeight g _) : ℂ),
    hn,integral_const_mul,normalWindow_reflect_norm,← mul_assoc]
  exact (placeLogWeight_summable g hz).mul_right _

theorem movingPlace_transform (g : L ≃ₐ[ℚ] L) {v : ℝ≥0} (hv : v ≠ 0)
    {b : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : 0 < z.re) :
    (∫ Y : ℝ, ((∑' p, movingPlaceTerm g v b Y p : ℝ) : ℂ) * Complex.exp (-z * Y)) =
      placeLaplace g z * (logIntervalFactor b z * Complex.exp ((v:ℂ)*z^2/2)) := by
  let f := fun (p : ℕ) (Y : ℝ) => (movingPlaceTerm g v b Y p : ℂ) * Complex.exp (-z * Y)
  have hi (p : ℕ) : Integrable (f p) := by
    simp only [f,movingPlaceTerm,Complex.ofReal_mul,mul_assoc]
    exact (normalWindow_reflect_integrable hv hb (Real.log p) z).const_mul _
  simp_rw [Complex.ofReal_tsum,← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi (movingPlace_norm_sum g v b hz),
    placeLaplace,← tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [f,movingPlaceTerm,Complex.ofReal_mul,mul_assoc,integral_const_mul,
    normalWindow_reflect_transform hv hb]

end FormalDerivativeRiemann.Dedekind
