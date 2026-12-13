import FormalDerivativeRiemann.DedekindFibreSignature

/-! The cone point of the unit ideal supplies absolute integrability on every
positive fibre. Only the discriminant dilation remains after translation. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem MeasureTheory
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem radialGaussian_integrable {u : ℝ} (hu : 0 < u) :
    Integrable (fun x : logSpace K =>
      radialGaussian (|(discr K : ℝ)| ^ (-(1:ℝ)/2) * u) x) := by
  let A : ClassIdeals K 1 := ⟨1, map_one _⟩
  let J := inverseRep K 1
  let a := (coneClassEquiv (inverseRep_mk K 1)).symm (A, 1)
  let t := u / coneHeight K J a
  have ht : 0 < t := div_pos hu (coneHeight_pos J a)
  have he : coneHeight K J a * t = u := mul_div_cancel₀ _ (coneHeight_pos J a).ne'
  have hi := (measurePreserving_add_left volume (-displacement a.val)).integrable_comp_of_integrable
    (coneGaussian_integrable t a)
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change coneGaussian t a (-displacement a.val + x) = _
  rw [coneGaussian_radial a ht, add_neg_cancel_left, he]

theorem placeDensity_integrable {u : ℝ} (hu : 0 < u) :
    Integrable (fun x : logSpace K => ∏ w, placeDensity w
      (logFibre (Real.log (|(discr K : ℝ)| ^ (-(1:ℝ)/2) * u)) x w)) := by
  simp_rw [radialGaussian_product]
  exact (radialGaussian_integrable K hu).const_mul _

theorem archProfile_eq_orbitProfile {u : ℝ} (hu : 0 < u) :
    archProfile K u = (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K) * orbitProfile K u := by
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have h := placeDensity_signature K _ (placeDensity_integrable K hu)
  rw [Real.exp_log (mul_pos (Real.rpow_pos_of_pos hd _) hu)] at h
  exact h.symm.trans (orbitProfile_place_integral K u)

end FormalDerivativeRiemann.Dedekind
