import FormalDerivativeRiemann.DedekindGaussianScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The multiplicative ideal fixes the period lattice, while the additive trace
pairing selects its characters. Unfolding uses absolute integrability on the
mixed space; no pointwise Fourier inversion is assumed. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary MeasureTheory
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

noncomputable def idealPeriod (a : InfinitePlace K → ℝ) (x : mixedSpace K) : ℂ :=
  ∑' u : idealLattice K I, mixedGaussian a (u.val + x)

theorem dual_phase_translate (y : idealLattice K (tracePartner I))
    (u : idealLattice K I) (x : mixedSpace K) :
    tracePhase (traceReadout y.val (u.val + x)) = tracePhase (traceReadout y.val x) := by
  obtain ⟨n, hn⟩ := (integralFrequency_iff I).mpr y.property u.val u.property
  have hphase : tracePhase (n : ℝ) = 1 := by
    unfold tracePhase
    convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
    push_cast
    ring
  rw [map_add, tracePhase_add, traceReadout_comm u.val y.val, hn, hphase, one_mul]

private theorem unfold_ideal {s : Set (mixedSpace K)}
    (hs : IsAddFundamentalDomain (idealLattice K I) s)
    (f : mixedSpace K → ℂ) (hf : Integrable f) :
    (∫ x in s, ∑' u : idealLattice K I, f (u.val + x)) = ∫ x, f x := by
  have : VAddInvariantMeasure (idealLattice K I) (mixedSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (idealLattice K I).toAddSubgroup (mixedSpace K) volume)
  rw [integral_tsum]
  · exact (hs.integral_eq_tsum'' f hf).symm
  · intro u
    exact (hf.1.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume u.val).quasiMeasurePreserving).restrict
  · exact ne_of_lt ((hs.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm.trans_lt hf.2)

theorem idealPeriod_coefficient (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w)
    (y : idealLattice K (tracePartner I)) {s : Set (mixedSpace K)}
    (hs : IsAddFundamentalDomain (idealLattice K I) s) :
    (∫ x in s, tracePhase (traceReadout y.val x) * idealPeriod I a x) /
      (ZLattice.covolume (idealLattice K I) : ℂ) =
      (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ y.val := by
  rw [← idealGaussian_coefficient I a ha, ← unfold_ideal I hs _ (mixedGaussian_integrable ha y.val)]
  simp_rw [dual_phase_translate I y, idealPeriod, tsum_mul_left]

theorem idealPeriod_basis_coefficient (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w)
    (y : idealLattice K (tracePartner I)) :
    (∫ x in ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I),
      tracePhase (traceReadout y.val x) * idealPeriod I a x) /
      (ZLattice.covolume (idealLattice K I) : ℂ) =
      (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ y.val :=
  idealPeriod_coefficient I a ha y (fundamentalDomain_idealLattice K I)

end FormalDerivativeRiemann.Dedekind
