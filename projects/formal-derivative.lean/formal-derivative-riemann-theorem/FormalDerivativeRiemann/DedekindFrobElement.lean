import FormalDerivativeRiemann.DedekindFrobChain

/-! A single prescribed arithmetic Frobenius element can be realized by changing the place above each contributing prime. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem inFrobClass_mk_iff {P : ℚ[X]} (g : P.Gal) (p : ℕ) :
    inFrobClass P (ConjClasses.mk g) p ↔ IsRootFrobenius P p g := by
  refine ⟨?_,fun h => ⟨g,h,rfl⟩⟩
  rintro ⟨t,ht,he⟩
  exact ht.of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp he)

noncomputable def elementBand (P : ℚ[X]) (g : P.Gal) (n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n, ((if IsRootFrobenius P p g then 1 else 0 : ℕ):ℝ) *
    Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) - conjugacyMass (ConjClasses.mk g) * Real.log n

theorem elementBand_eq {P : ℚ[X]} (g : P.Gal) :
    elementBand P g = frobBand P (ConjClasses.mk g) := by
  funext n
  simp only [elementBand,frobBand,inFrobClass_mk_iff]

theorem elementBand_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ g : (minpoly ℚ (θ:K)).Gal,
      (∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ IsRootFrobenius (minpoly ℚ (θ:K)) p g) ∧
      bandRisesBelow (elementBand (minpoly ℚ (θ:K)) g) ρ.re ∧
      ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
        bandChain (elementBand (minpoly ℚ (θ:K)) g) a b c := by
  obtain ⟨C,hC⟩ := frobBand_choice θ he hd hz hlo hlt
  obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨c,hl,hc⟩ := exists_between hlo
  refine ⟨g,fun N => ?_,?_⟩
  · obtain ⟨p,hp,hn,hg⟩ := frobBand_prime_above (hC c hl hc) N
    exact ⟨p,hp,hn,(inFrobClass_mk_iff g p).mp hg⟩
  · rw [elementBand_eq]
    exact ⟨hC,fun _ _ _ ha hab hbc hr => hC.chain (frobBand_growth _ _) ha hab hbc hr⟩

end FormalDerivativeRiemann.Dedekind
