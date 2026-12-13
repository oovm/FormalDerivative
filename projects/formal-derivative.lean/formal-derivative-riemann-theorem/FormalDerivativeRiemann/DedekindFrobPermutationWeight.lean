import FormalDerivativeRiemann.DedekindFrobFiniteComparison
import FormalDerivativeRiemann.DedekindLinearPrincipal

/-! Average the fixed-point character over the actual unramified place masses above each large prime. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def permutationMultiplicity (P : ℚ[X]) (g : P.Gal) : ℕ :=
  classFixedCount (P.rootSet ℂ) (ConjClasses.mk g)

noncomputable def permutationWeight (P : ℚ[X]) (p : ℕ) : ℝ :=
  ∑ g : P.Gal, (permutationMultiplicity P g : ℝ) * placeLogWeight g p

theorem permutationWeight_eq (θ : 𝓞 K) (he : 0 < θ.exponent)
    {p : ℕ} (ht : frobThreshold θ < p) :
    permutationWeight (minpoly ℚ (θ:K)) p = linearLogWeight K p := by
  let P := minpoly ℚ (θ:K)
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    have hi := minpoly.irreducible (IsIntegral.of_finite ℚ (θ:K))
    have hm := minpoly.monic (IsIntegral.of_finite ℤ θ)
    have hP := integer_minpoly_map θ
    have hsum := rootPlaceMass_sum hm hP hi (p := p) (max_lt_iff.mp ht).2
    obtain ⟨g,_,hfix,hc⟩ := frobClass_at_prime θ he hp ht
    have hh (t : P.Gal) : (permutationMultiplicity P t : ℝ) * placeLogWeight t p =
        linearLogWeight K p * rationalPlaceMass P.SplittingField p t := by
      unfold placeLogWeight placePrimeMass linearLogWeight
      rw [dite_eq_left hp,ite_eq_left hp]
      by_cases hf : IsRootFrobenius P p t
      · have heq : permutationMultiplicity P t = linearMultiplicity K p := by
          unfold permutationMultiplicity
          rw [← (hc (ConjClasses.mk t)).mp ⟨t,hf,rfl⟩]
          exact hfix
        rw [heq]
        ring
      · rw [rootPlaceMass_zero hf]
        ring
    unfold permutationWeight
    rw [sum_congr rfl (fun t _ => hh t)]
    exact (Finset.mul_sum (Finset.univ : Finset P.Gal)
      (fun t : P.Gal => rationalPlaceMass P.SplittingField p t) (linearLogWeight K p)).symm.trans
      (by rw [hsum,mul_one])
  · simp [permutationWeight,linearLogWeight,placeLogWeight,placePrimeMass,hp]

end FormalDerivativeRiemann.Dedekind
