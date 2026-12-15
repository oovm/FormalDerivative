import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The Jacobian of real coordinates in a lattice basis with arbitrary Haar volume. -/
namespace FormalDerivativeElementary
open MeasureTheory MeasureTheory.Measure Module
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {E d : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype d] (b : Basis d ℝ E)
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem lattice_map_volume (h : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) μ) :
    μ.map b.equivFun = ENNReal.ofReal (ZLattice.covolume L μ) • (volume : Measure (d → ℝ)) := by
  let D := ZSpan.fundamentalDomain (Pi.basisFun ℝ d)
  have hv : volume D = 1 := by
    rw [show D = _ from ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have hp : b.equivFun ⁻¹' D = ZSpan.fundamentalDomain b := by
    ext x
    simp [D, ZSpan.mem_fundamentalDomain, Basis.equivFun_apply]
  have he := Measure.isAddLeftInvariant_eq_smul (μ.map b.equivFun) volume
  have hm := congrArg (fun ν : Measure (d → ℝ) => ν D) he
  have hme : Measurable b.equivFun := b.equivFun.toContinuousLinearEquiv.continuous.measurable
  simp only [Measure.map_apply hme
    (show MeasurableSet D from ZSpan.fundamentalDomain_measurableSet _), hp,
    smul_apply, hv] at hm
  change μ (ZSpan.fundamentalDomain b) = ((μ.map b.equivFun).addHaarScalarFactor volume : ℝ≥0∞) * 1 at hm
  rw [mul_one] at hm
  rw [he, ZLattice.covolume_eq_measure_fundamentalDomain L μ h, measureReal_def, hm,
    ENNReal.ofReal_toReal ENNReal.coe_ne_top]
  rfl

theorem lattice_integral_coordinates (h : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) μ)
    (f : E → ℂ) :
    (∫ x : d → ℝ, f (b.equivFun.symm x)) = (∫ y, f y ∂μ) / (ZLattice.covolume L μ : ℂ) := by
  have hb : MeasurableEmbedding b.equivFun :=
    b.equivFun.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hi := hb.integral_map (μ := μ) (fun x => f (b.equivFun.symm x))
  rw [lattice_map_volume b L μ h, integral_smul_measure,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L μ).le, Complex.real_smul] at hi
  simp only [LinearEquiv.symm_apply_apply] at hi
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos L μ).ne')).mpr
    ((mul_comm _ _).trans hi)

end FormalDerivativeElementary
