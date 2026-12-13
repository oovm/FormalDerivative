import FormalDerivativeRiemann.DedekindIdealPoisson

/-! Isolate the two constant terms before unfolding the unit orbits.
The origin has an infinite stabilizer when the unit rank is positive. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

noncomputable def puncturedTheta (a : InfinitePlace K → ℝ) : ℂ :=
  ∑' u : {u : idealLattice K I // u ≠ 0}, mixedGaussian a u.val.val

theorem idealGaussian_zero (a : InfinitePlace K → ℝ) :
    mixedGaussian a 0 = 1 := by
  simp [mixedGaussian, realGaussian, complexGaussian]

theorem puncturedTheta_summable (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    Summable (fun u : {u : idealLattice K I // u ≠ 0} => ‖mixedGaussian a u.val.val‖) := by
  have h := idealPeriod_summable I a ha 0
  simp only [add_zero] at h
  exact h.subtype (fun u => u ≠ 0)

theorem idealGaussian_split (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    (∑' u : idealLattice K I, mixedGaussian a u.val) = 1 + puncturedTheta I a := by
  have hs : Summable (fun u : idealLattice K I => mixedGaussian a u.val) := by
    simpa only [add_zero] using (idealPeriod_summable I a ha 0).of_norm
  rw [← hs.tsum_subtype_add_tsum_subtype_compl {0}]
  refine congrArg₂ (· + ·) ?_ rfl
  let z : ({0} : Set (idealLattice K I)) := ⟨0, rfl⟩
  rw [tsum_eq_single z (fun u hu => absurd (Subsingleton.elim u z) hu)]
  exact idealGaussian_zero a

/-- Both nonzero sums run over actual points, with no choice of orbit representatives. -/
theorem puncturedTheta_poisson (a : InfinitePlace K → ℝ) (ha : ∀ w, 0 < a w) :
    1 + puncturedTheta I a =
      (thetaScale I a : ℂ)⁻¹ * (1 + puncturedTheta (tracePartner I) a⁻¹) := by
  rw [← idealGaussian_split I a ha,
    ← idealGaussian_split (tracePartner I) a⁻¹ (fun w => inv_pos.mpr (ha w))]
  exact idealGaussian_poisson I a ha

end FormalDerivativeRiemann.Dedekind
