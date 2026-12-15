import FormalDerivativeElementary.LatticeJacobian
import FormalDerivativeElementary.TraceLatticeCoordinates
import FormalDerivativeElementary.MixedGaussianDecay
import FormalDerivativeRiemann.DedekindPeriodConvergence

/-! Simultaneous translation and modulation on a fractional ideal.
The modulation frequency need not be integral on the period lattice. -/
namespace FormalDerivativeRiemann.Dedekind
open MeasureTheory NumberField NumberField.mixedEmbedding FormalDerivativeElementary Module
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
variable (a : InfinitePlace K → ℝ) (u v : mixedSpace K)
local notation "D" => Free.ChooseBasisIndex ℤ I
local notation "B" => fractionalIdealLatticeBasis K I

noncomputable def modulated (x : mixedSpace K) : ℂ :=
  tracePhase (traceReadout v x) * mixedGaussian a x

private theorem modulated_cont : Continuous (modulated a v) := by
  have h : Continuous tracePhase := by unfold tracePhase; fun_prop
  exact (h.comp (traceReadout v).continuous_of_finiteDimensional).mul (continuous_mixedGaussian a)

private theorem modulated_norm (x : mixedSpace K) :
    ‖modulated a v x‖ = ‖mixedGaussian a x‖ := by
  simp [modulated, tracePhase, Complex.norm_exp]

noncomputable def modulatedCoordinates (x : D → ℝ) :=
  modulated a v ((B).equivFun.symm x)

private theorem modulated_period (ha : ∀ w, 0 < a w) :
    Continuous fun x => ∑' n : D → ℤ, modulatedCoordinates I a v (Torus.shift n x) := by
  obtain ⟨_,hc,h⟩ := mixedGaussian_decay ha
  have hh := continuous_lattice_periodization (idealLattice K I) (modulated_cont a v) hc
    (fun x => (modulated_norm a v x).trans_le (h x))
  refine (hh.comp (B).equivFun.symm.toContinuousLinearEquiv.continuous).congr fun x => ?_
  change (∑' n : idealLattice K I, modulated a v (n.val + (B).equivFun.symm x)) = _
  rw [← (latticePointEquiv I).tsum_eq
    (fun n => modulated a v (n.val + (B).equivFun.symm x))]
  refine tsum_congr fun n => ?_
  change modulated a v (latticePoint I n + (B).equivFun.symm x) =
    modulated a v ((B).equivFun.symm ((fun i => (n i : ℝ)) + x))
  rw [map_add, latticePoint]

theorem modulated_sample (ha : ∀ w, 0 < a w) (m : D → ℤ) :
    Torus.sample (modulatedCoordinates I a v) m =
      (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ (tracePoint I m + v) := by
  rw [← idealGaussian_coefficient I a ha,
    ← lattice_integral_coordinates _ _ _ (fundamentalDomain_idealLattice K I)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [tracePoint_phase I m x, modulatedCoordinates, modulated, ← mul_assoc, ← tracePhase_add]
  congr 2
  rw [traceReadout_comm _ (tracePoint I m + v), map_add,
    traceReadout_comm (tracePoint I m) ((B).equivFun.symm x),
    traceReadout_comm v ((B).equivFun.symm x)]

/-- Both offsets are free. In particular the dual series can have no zero frequency. -/
theorem idealGaussian_twisted (ha : ∀ w, 0 < a w) :
    HasSum (fun y : idealLattice K (tracePartner I) =>
      tracePhase (-traceReadout y.val u) *
        ((thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ (y.val + v)))
      (∑' x : idealLattice K I, modulated a v (x.val + u)) := by
  let f := modulatedCoordinates I a v
  have hc : Continuous f := (modulated_cont a v).comp (B).equivFun.symm.toContinuousLinearEquiv.continuous
  obtain ⟨F,hF⟩ := Torus.descend f (modulated_period I a v ha)
  have he : UnitAddTorus.mFourierCoeff F = fun m : D → ℤ =>
      (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ (tracePoint I m + v) := by
    funext m
    refine (Torus.coefficient f hc F hF m ?_).trans (modulated_sample I a v ha m)
    by_contra hn
    apply mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (thetaScale_pos I a ha).ne'))
      (mixedGaussian_ne_zero a⁻¹ (tracePoint I m + v))
    exact (modulated_sample I a v ha m).symm.trans (integral_undef hn)
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [he]
    have hsum : Summable (fun y : idealLattice K (tracePartner I) =>
        (thetaScale I a : ℂ)⁻¹ * mixedGaussian a⁻¹ (y.val + v)) :=
      (idealPeriod_summable (tracePartner I) a⁻¹ (fun w => inv_pos.mpr (ha w)) v).of_norm.mul_left _
    exact (tracePointEquiv I).summable_iff.mpr hsum
  have hp := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs
    (Torus.project ((B).equivFun u))
  rw [he, hF] at hp
  rw [← (tracePointEquiv I).hasSum_iff, ← (latticePointEquiv I).tsum_eq
    (fun x => modulated a v (x.val + u))]
  have ht (n : D → ℤ) : f (Torus.shift n ((B).equivFun u)) =
      modulated a v ((latticePointEquiv I n).val + u) := by
    change modulated a v ((B).equivFun.symm ((fun i => (n i : ℝ)) + (B).equivFun u)) =
      modulated a v (latticePoint I n + u)
    rw [map_add, LinearEquiv.symm_apply_apply, latticePoint]
  simp_rw [ht] at hp
  refine hp.congr_fun fun m => ?_
  have hχ := tracePoint_phase I (-m) ((B).equivFun u)
  rw [neg_neg, LinearEquiv.symm_apply_apply] at hχ
  have hn : tracePoint I (-m) = -tracePoint I m := by
    simp only [tracePoint, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  rw [hn, traceReadout_comm, map_neg, traceReadout_comm] at hχ
  rw [smul_eq_mul, hχ, mul_comm]
  rfl

end FormalDerivativeRiemann.Dedekind
