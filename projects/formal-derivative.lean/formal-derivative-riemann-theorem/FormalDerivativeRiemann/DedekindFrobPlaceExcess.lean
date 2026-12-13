import FormalDerivativeRiemann.DedekindFrobPlaceGrowth

/-! Fix one automorphism before all exponents and obtain arbitrarily large excess and separated windows for its actual place weights. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem placeBand_rises {A : ℤ[X]} {P : ℚ[X]} (hm : A.Monic) (hP : A.map (algebraMap ℤ ℚ) = P)
    (hi : Irreducible P) (g : P.Gal) {β : ℝ}
    (h : bandRisesBelow (elementBand P g) β) :
    bandRisesBelow (placeBand P.SplittingField g) β := by
  intro c ha hb D hD N
  have hpos := frobFactor_pos P g
  obtain ⟨n,l,r,hn,h₂,hl,hlr,hu,hs⟩ := h c ha hb (frobFactor P g * D)
    (mul_nonneg hpos.le hD) (max N (6 * separationNorm (integralConjugate hm hP)))
  have ht : separationNorm (integralConjugate hm hP) ≤ l := by omega
  rw [mul_assoc,← placeBand_diff hm hP hi g ht hlr] at hs
  exact ⟨n,l,r,by omega,h₂,hl,hlr,hu,lt_of_mul_lt_mul_left hs hpos.le⟩

theorem placeBand_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ g : (minpoly ℚ (θ:K)).Gal,
      bandRisesBelow (placeBand (minpoly ℚ (θ:K)).SplittingField g) ρ.re ∧
      ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
        bandChain (placeBand (minpoly ℚ (θ:K)).SplittingField g) a b c := by
  obtain ⟨g,_,hr,_⟩ := elementBand_of_zero θ he hd hz hlo hlt
  have hm := minpoly.monic (IsIntegral.of_finite ℤ θ)
  have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
  have h := placeBand_rises hm (integer_minpoly_map θ) hi g hr
  exact ⟨g,h,fun _ _ _ ha hab hbc hc => h.chain (placeBand_growth _ g) ha hab hbc hc⟩

end FormalDerivativeRiemann.Dedekind
