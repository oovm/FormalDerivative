import FormalDerivativeRiemann.DedekindClassAverage

/-! The absolute norm of the cone point contributes only a radial shift.
The other logarithms translate Lebesgue measure without a Jacobian. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
variable {J : (Ideal (𝓞 K))⁰}

noncomputable def radialGaussian (u : ℝ) (x : logSpace K) : ℂ :=
  mixedGaussian (archAxes (Real.log u) x) 1

noncomputable def orbitProfile (K : Type*) [Field K] [NumberField K] (u : ℝ) : ℂ :=
  ∫ x : logSpace K, radialGaussian (|(discr K : ℝ)| ^ (-(1:ℝ)/2) * u) x

theorem cone_radius_eq (a : idealSet K J) (t : ℝ) :
    t / traceVolume (FractionalIdeal.mk0 K J) * mixedEmbedding.norm a.val =
      |(discr K : ℝ)| ^ (-(1:ℝ)/2) * (coneHeight K J a * t) := by
  rw [traceVolume_eq, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast, coneHeight, neg_div, Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem coneGaussian_radial (a : idealSet K J) {t : ℝ} (ht : 0 < t) (x : logSpace K) :
    coneGaussian t a x =
      radialGaussian (|(discr K : ℝ)| ^ (-(1:ℝ)/2) * (coneHeight K J a * t))
        (displacement a.val + x) := by
  have hn := (norm_pos_of_mem a.property.1).ne'
  rw [radialGaussian, ← cone_radius_eq,
    Real.log_mul (div_pos ht (traceVolume_pos _)).ne' hn,
    funext (archAxes_displace _ x hn), mixedGaussian_product, mul_one]
  rfl

theorem coneGaussian_integral_radial (a : idealSet K J) {t : ℝ} (ht : 0 < t) :
    (∫ x, coneGaussian t a x) = orbitProfile K (coneHeight K J a * t) := by
  simp_rw [coneGaussian_radial a ht]
  unfold orbitProfile
  rw [integral_add_left_eq_self]

theorem classAverage_radial_hasSum (b : LogWeight K) {C : ClassGroup (𝓞 K)}
    (hJ : ClassGroup.mk0 J = C⁻¹) {t : ℝ} (ht : 0 < t) :
    HasSum (fun a : idealSet K J => orbitProfile K (coneHeight K J a * t))
      (classAverage b C t) := by
  refine (classAverage_cone_hasSum b hJ ht).congr_fun fun a => ?_
  exact (coneGaussian_integral_radial a ht).symm

end FormalDerivativeRiemann.Dedekind
