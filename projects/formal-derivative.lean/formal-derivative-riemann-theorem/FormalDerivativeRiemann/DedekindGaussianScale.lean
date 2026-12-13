import FormalDerivativeElementary.MixedGaussian
import FormalDerivativeRiemann.DedekindTraceClasses

/-! In ordinary mixed-space volume the complex directions contribute 2^(-r₂).
After division by the lattice covolume only the arithmetic scale remains. -/
namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open FormalDerivativeElementary MeasureTheory Finset
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : InfinitePlace K → ℝ)

noncomputable def thetaScale : ℝ := traceVolume I * archScale a

theorem traceVolume_pos : 0 < traceVolume I := by
  rw [traceVolume_eq]
  have hn : 0 < FractionalIdeal.absNorm I.val :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm fun h =>
      I.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h))
  exact mul_pos (Rat.cast_pos.mpr hn)
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))))

theorem thetaScale_pos (ha : ∀ w, 0 < a w) : 0 < thetaScale I a :=
  mul_pos (traceVolume_pos I) (archScale_pos ha)

theorem thetaScale_dual :
    thetaScale (tracePartner I) a⁻¹ = (thetaScale I a)⁻¹ := by
  have hi : traceVolume (tracePartner I) = (traceVolume I)⁻¹ :=
    eq_inv_of_mul_eq_one_left (traceVolume_mul I)
  have hs : archScale a⁻¹ = (archScale a)⁻¹ := by
    simp only [archScale, Pi.inv_apply, inv_pow, prod_inv_distrib]
  rw [thetaScale, thetaScale, hi, hs, mul_inv]

private theorem normalize_factor (b a v g : ℂ) :
    (b * a)⁻¹ * g / v = (b * v * a)⁻¹ * g := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem idealGaussian_coefficient (ha : ∀ w, 0 < a w) (y : mixedSpace K) :
    (∫ x : mixedSpace K, tracePhase (traceReadout y x) * mixedGaussian a x) /
        (ZLattice.covolume (idealLattice K I) : ℂ) =
      (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ y := by
  rw [mixedGaussian_fourier ha, thetaScale, traceVolume, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  exact normalize_factor _ _ _ _

theorem idealGaussian_dual_coefficient (ha : ∀ w, 0 < a w)
    (y : idealLattice K (tracePartner I)) :
    integralFrequency I y.val ∧
    (∫ x : mixedSpace K, tracePhase (traceReadout y.val x) * mixedGaussian a x) /
        (ZLattice.covolume (idealLattice K I) : ℂ) =
      (thetaScale (tracePartner I) a⁻¹ : ℂ) * mixedGaussian a⁻¹ y.val := by
  refine ⟨(integralFrequency_iff I).mpr y.property, ?_⟩
  rw [idealGaussian_coefficient I a ha, thetaScale_dual, Complex.ofReal_inv]

end FormalDerivativeRiemann.Dedekind
