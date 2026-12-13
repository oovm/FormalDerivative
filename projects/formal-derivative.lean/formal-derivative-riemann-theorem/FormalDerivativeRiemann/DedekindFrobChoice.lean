import FormalDerivativeRiemann.DedekindFrobReconstruction

/-! Select one intrinsic class before choosing any growth exponent, multiplier or scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem frobBand_choice (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ C : ConjClasses (minpoly ℚ (θ:K)).Gal,
      bandRisesBelow (frobBand (minpoly ℚ (θ:K)) C) ρ.re := by
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  obtain ⟨k,hk,hr⟩ := rootBand_choice K hi hd hz hlo hlt
  rw [← hd] at hk
  have ht : bandRisesBelow (∑ C : ConjClasses (minpoly ℚ (θ:K)).Gal with
      classFixedCount ((minpoly ℚ (θ:K)).rootSet ℂ) C = k,
      frobBand (minpoly ℚ (θ:K)) C) ρ.re := by
    intro c ha hb D hD N
    obtain ⟨n,l,r,hn,h₂,hl,hlr,hu,hs⟩ := hr c ha hb D hD (max N (6*frobThreshold θ))
    refine ⟨n,l,r,by omega,h₂,hl,hlr,hu,?_⟩
    rw [Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib,
      frobBand_reconstruct θ he hk (by omega) hlr]
    exact hs
  obtain ⟨C,_,hC⟩ := bandRisesBelow.sum_choice hlo ht
  exact ⟨C,hC⟩

end FormalDerivativeRiemann.Dedekind
